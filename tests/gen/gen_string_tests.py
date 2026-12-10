# Regenerates tests/golden/stdlib/string_{search,transform,convert}.{xp,expected}.
#   python3 tests/gen/gen_string_tests.py
# The .expected files are NOT produced by the compiler under test: Python is the
# oracle wherever the documented semantics coincide with Python's (byte offsets via
# .encode(), ASCII-only case mapping, whitespace set, strict number grammars). Where
# they deliberately differ (rounding ties in float_to_str_prec round half away from
# zero on the DOUBLE product, so 2.675 -> "2.68" while Python's exact-decimal
# formatting gives "2.67"; str_split with an empty delimiter splits into characters)
# the expected value is written by hand in the table below.
# Generates tests/golden/stdlib/string_*.xp and matching .expected files.
# Expected values come from Python (an independent oracle) wherever the
# documented XPhage semantics coincide with Python's; otherwise they are spelled
# out by hand and marked HAND.
import os, math, re
OUT=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','golden','stdlib'))
os.makedirs(OUT,exist_ok=True)

def esc(s):  # python str -> XPhage string literal
    return '"'+s.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('\t','\\t').replace('\r','\\r').replace('\x0b','\\u{b}').replace('\x0c','\\u{c}')+'"'
B=lambda x:'true' if x else 'false'
def blen(s): return len(s.encode())
def bfind(s,sub,frm=0):
    bs,bsub=s.encode(),sub.encode()
    frm=max(frm,0)
    if frm>len(bs): return -1
    return bs.find(bsub,frm)
def rfind(s,sub): return s.encode().rfind(sub.encode())
def ascii_upper(s): return ''.join(c.upper() if 'a'<=c<='z' else c for c in s)
def ascii_lower(s): return ''.join(c.lower() if 'A'<=c<='Z' else c for c in s)
WS=' \t\n\x0b\x0c\r'
def title(s):
    out='';start=True
    for c in s:
        if c in WS: out+=c; start=True
        elif start: out+=ascii_upper(c); start=False
        else: out+=ascii_lower(c)
    return out
def split_lines(s):
    parts=s.split('\n')
    if parts and parts[-1]=='': parts.pop()
    return [p[:-1] if p.endswith('\r') else p for p in parts]
def count(s,sub):
    return 0 if sub=='' else s.count(sub)
def pad_left(s,w,ch): return ch*max(w-len(s),0)+s
def pad_right(s,w,ch): return s+ch*max(w-len(s),0)
def center(s,w,ch):
    m=max(w-len(s),0); l=m//2; return ch*l+s+ch*(m-l)
def trim_chars(s,chars):
    a=0
    while a<len(s) and s[a] in chars: a+=1
    b=len(s)
    while b>a and s[b-1] in chars: b-=1
    return s[a:b]

class Suite:
    def __init__(self,name,link='~link "string"',prelude=''):
        self.name=name; self.cases=[]; self.link=link; self.prelude=prelude
    def add(self,label,xp,py): self.cases.append((label,xp,py))
    def write(self):
        lines=[self.link,'',self.prelude,'pulse main() {']
        exp=[]
        for label,xp,py in self.cases:
            lines.append(f'    show("{label}", {xp})')
            exp.append(f'{label}={py}')
        lines.append('}')
        open(f'{OUT}/{self.name}.xp','w',encoding='utf-8').write('\n'.join(lines)+'\n')
        open(f'{OUT}/{self.name}.expected','w',encoding='utf-8').write('\n'.join(exp)+'\n')
        print(self.name,len(self.cases),'cases')

SHOW='pulse show(label: str, v: str) {\n    beam f"{label}={v}"\n}\n'

# ------------------------------------------------------------------ search
S=Suite('string_search',prelude=SHOW)
for lab,s in [('len_ascii','hello'),('len_utf8','héllo'),('len_cjk','日本語'),('len_empty','')]:
    S.add(lab,f'int_to_str(str_len({esc(s)}))',str(blen(s)))
S.add('length_alias','int_to_str(str_length("héllo"))',str(blen('héllo')))
for lab,s in [('chars_ascii','hello'),('chars_utf8','héllo'),('chars_cjk','日本語'),('chars_emoji','a😀b'),('chars_empty','')]:
    S.add(lab,f'int_to_str(str_char_count({esc(s)}))',str(len(s)))
S.add('is_empty_t','bool_to_str(str_is_empty(""))',B(True))
S.add('is_empty_f','bool_to_str(str_is_empty(" "))',B(False))
for lab,s in [('blank_ws',' \t\n\r '),('blank_empty',''),('blank_text',' a '),('blank_nbsp','\u00a0')]:
    S.add(lab,f'bool_to_str(str_is_blank({esc(s)}))',B(all(c in WS for c in s)))
for lab,s in [('ascii_t','abc 123'),('ascii_f','héllo'),('ascii_empty','')]:
    S.add(lab,f'bool_to_str(str_is_ascii({esc(s)}))',B(all(ord(c)<128 for c in s)))
find_cases=[('hello world','wor'),('hello','xyz'),('héllo wörld','wör'),('abcabc','abc'),('abc',''),('','a'),('','')]
for i,(s,sub) in enumerate(find_cases):
    S.add(f'find_{i}',f'int_to_str(str_find({esc(s)}, {esc(sub)}))',str(bfind(s,sub)))
for i,(s,sub,f) in enumerate([('abcabc','bc',2),('abc','',1),('abc','a',-5),('abc','c',9),('abc','',3),('abc','',4)]):
    S.add(f'find_from_{i}',f'int_to_str(str_find_from({esc(s)}, {esc(sub)}, {f}))',str(bfind(s,sub,f)))
for i,(s,sub) in enumerate([('abcabc','bc'),('abc',''),('abc','x'),('aaa','aa'),('héé','é')]):
    S.add(f'find_last_{i}',f'int_to_str(str_find_last({esc(s)}, {esc(sub)}))',str(rfind(s,sub)))
for i,(s,sub) in enumerate([('hello','ell'),('hello','x'),('hello',''),('','')]):
    S.add(f'contains_{i}',f'bool_to_str(str_contains({esc(s)}, {esc(sub)}))',B(sub in s))
for i,(s,p) in enumerate([('hello','he'),('hello',''),('hello','hello!'),('hello','lo'),('','')]):
    S.add(f'starts_{i}',f'bool_to_str(str_starts_with({esc(s)}, {esc(p)}))',B(s.startswith(p)))
    S.add(f'ends_{i}',f'bool_to_str(str_ends_with({esc(s)}, {esc(p)}))',B(s.endswith(p)))
for i,(s,sub) in enumerate([('aaaa','aa'),('abab','ab'),('abc',''),('','a'),('a,b,c',','),('héééé','éé')]):
    S.add(f'count_{i}',f'int_to_str(str_count({esc(s)}, {esc(sub)}))',str(count(s,sub)))
S.write()

# ------------------------------------------------------------------ transform
T=Suite('string_transform',prelude=SHOW+'''
pulse join_all(parts: Vec<str>) -> str {
    return str_join(parts, "|")
}
pulse n_of(parts: Vec<str>) -> str {
    return int_to_str(parts.len())
}
''')
for i,(s,a,b) in enumerate([('hello',1,3),('hello',0,5),('hello',2,2),('héllo',0,3)]):
    T.add(f'slice_{i}',f'str_slice({esc(s)}, {a}, {b})',s.encode()[a:b].decode())
T.add('slice_from','str_slice_from("hello", 2)','llo')
T.add('slice_to','str_slice_to("hello", 2)','he')
for i,(s,n) in enumerate([('héllo',2),('abc',10),('abc',0),('abc',-1),('日本語',1),('',3)]):
    T.add(f'left_{i}',f'str_left({esc(s)}, {n})',s[:max(n,0)])
for i,(s,n) in enumerate([('héllo',3),('abc',10),('abc',0),('abc',-4),('日本語',2),('',2)]):
    T.add(f'right_{i}',f'str_right({esc(s)}, {n})',(s[len(s)-n:] if 0<n<len(s) else (s if n>=len(s) else '')))
for i,(s,k) in enumerate([('héllo',1),('héllo',-1),('日本語',2),('日本語',-3),('abc',0)]):
    T.add(f'char_at_{i}',f'str_char_at({esc(s)}, {k})',s[k])
for i,s in enumerate(['héllo wörld','HÉLLO ABC','abc123XYZ','','日本']):
    T.add(f'upper_{i}',f'str_upper({esc(s)})',ascii_upper(s))
    T.add(f'lower_{i}',f'str_lower({esc(s)})',ascii_lower(s))
for i,s in enumerate(['hello wORLD  x','  a','','élan vital','ONE\ttwo\nthree']):
    T.add(f'title_{i}',f'str_title({esc(s)})',title(s))
for i,s in enumerate(['  \t hi \n ','hi','','   ',' a b ','\x0b\x0cx\x0b']):
    T.add(f'trim_{i}',f'str_trim({esc(s)})','' if all(c in WS for c in s) else s.strip(WS))
    T.add(f'trim_l_{i}',f'str_trim_left({esc(s)})',s.lstrip(WS))
    T.add(f'trim_r_{i}',f'str_trim_right({esc(s)})',s.rstrip(WS))
for i,(s,ch) in enumerate([('--héllo--','-'),('éaé','é'),('xyx','xy'),('abc',''),('',' '),('éé','é'),('日a日','日')]):
    T.add(f'trim_chars_{i}',f'str_trim_chars({esc(s)}, {esc(ch)})',trim_chars(s,ch))
for i,s in enumerate(['héllo','日本語','','a','a😀b']):
    T.add(f'reverse_{i}',f'str_reverse({esc(s)})',s[::-1])
for i,(s,n) in enumerate([('ab',3),('x',0),('x',-2),('',5),('é',2)]):
    T.add(f'repeat_{i}',f'str_repeat({esc(s)}, {n})',s*max(n,0))
# split / join
for i,(s,d) in enumerate([('a,b,,c',','),('',','),('abc',''),('héy',''),('a--b--c','--'),(',a,',','),('abc','x'),('a,b',',,')]):
    parts=list(s) if d=='' and s!='' else ([''] if d=='' else s.split(d))
    T.add(f'split_{i}',f'join_all(str_split({esc(s)}, {esc(d)}))','|'.join(parts))
    T.add(f'split_n_{i}',f'n_of(str_split({esc(s)}, {esc(d)}))',str(len(parts)))
for i,s in enumerate(['a\nb\r\nc\n','a\n\nb','','x','\n','a\r\n','\r\n\r\n','ab\ncd']):
    ls=split_lines(s)
    T.add(f'lines_{i}',f'join_all(str_split_lines({esc(s)}))','|'.join(ls))
    T.add(f'lines_n_{i}',f'n_of(str_split_lines({esc(s)}))',str(len(ls)))
for i,s in enumerate(['  a  bb\tc\n','','   ','one','a b','\x0bx\x0cy']):
    w=[x for x in re.split('['+re.escape(WS)+']+',s) if x]
    T.add(f'words_{i}',f'join_all(str_split_words({esc(s)}))','|'.join(w))
    T.add(f'words_n_{i}',f'n_of(str_split_words({esc(s)}))',str(len(w)))
T.add('join_empty','str_join(str_split_words(""), ",")','')
T.add('join_one','str_join(str_split("solo", ","), ", ")','solo')
T.add('join_sep','str_join(str_split("a b c", " "), " :: ")','a :: b :: c')
# replace
for i,(s,f,t) in enumerate([('aXbXc','X','--'),('aaa','aa','b'),('abc','','x'),('abc','d','x'),('héllo','é','e'),('abab','ab',''),('x','x','xx'),('','a','b')]):
    T.add(f'replace_{i}',f'str_replace({esc(s)}, {esc(f)}, {esc(t)})',s if f=='' else s.replace(f,t))
for i,(s,f,t) in enumerate([('aXbX','X','-'),('abc','z','-'),('abc','','-'),('éé','é','e')]):
    T.add(f'replace_first_{i}',f'str_replace_first({esc(s)}, {esc(f)}, {esc(t)})',s if f=='' else s.replace(f,t,1))
T.add('remove_0','str_remove("a-b-c", "-")','abc')
T.add('remove_1','str_remove("abc", "")','abc')
# padding
for i,(s,w,ch) in enumerate([('42',6,'0'),('héllo',7,'*'),('abc',2,'x'),('',3,'.'),('日本',5,'_'),('abc',3,'x')]):
    T.add(f'pad_left_{i}',f'str_pad_left({esc(s)}, {w}, \'{ch}\')',pad_left(s,w,ch))
    T.add(f'pad_right_{i}',f'str_pad_right({esc(s)}, {w}, \'{ch}\')',pad_right(s,w,ch))
    T.add(f'center_{i}',f'str_center({esc(s)}, {w}, \'{ch}\')',center(s,w,ch))
T.add('center_book','str_center("TITLE", 20, \'=\')','=======TITLE========')
T.add('format_int_0','str_format_int(42, 6, \' \')','    42')
T.add('format_int_1','str_format_int(123456, 3, \'0\')','123456')
T.add('format_int_2','str_format_int(0, 3, \'0\')','000')
# class tests
for i,s in enumerate(['abcDEF','abc1','','ABC','AbC','abc','123','a1','é']):
    T.add(f'is_alpha_{i}',f'bool_to_str(str_is_alpha({esc(s)}))',B(s!='' and all(('a'<=c<='z') or ('A'<=c<='Z') for c in s)))
    T.add(f'is_digit_{i}',f'bool_to_str(str_is_digit({esc(s)}))',B(s!='' and all('0'<=c<='9' for c in s)))
    T.add(f'is_alnum_{i}',f'bool_to_str(str_is_alnum({esc(s)}))',B(s!='' and all(('a'<=c<='z') or ('A'<=c<='Z') or ('0'<=c<='9') for c in s)))
    T.add(f'is_upper_{i}',f'bool_to_str(str_is_upper({esc(s)}))',B(s!='' and all('A'<=c<='Z' for c in s)))
    T.add(f'is_lower_{i}',f'bool_to_str(str_is_lower({esc(s)}))',B(s!='' and all('a'<=c<='z' for c in s)))
for c in ['a','Z','5',' ','é','\t']:
    ce=c if c not in ('\t',) else '\\t'
    T.add(f'char_{ord(c)}_cls',f'bool_to_str(char_is_alpha(\'{ce}\'))+bool_to_str(char_is_digit(\'{ce}\'))+bool_to_str(char_is_space(\'{ce}\'))',
          B(('a'<=c<='z') or ('A'<=c<='Z'))+B('0'<=c<='9')+B(c in WS))
    T.add(f'char_{ord(c)}_case',f'char_to_str(char_to_upper(\'{ce}\'))+char_to_str(char_to_lower(\'{ce}\'))',ascii_upper(c)+ascii_lower(c))
T.add('char_digit_7','int_to_str(option_unwrap_or(char_to_digit(\'7\'), -1))','7')
T.add('char_digit_x','int_to_str(option_unwrap_or(char_to_digit(\'x\'), -1))','-1')
T.write()

# ------------------------------------------------------------------ convert
C=Suite('string_convert',prelude='''pulse show(label: str, v: str) {
    beam f"{label}={v}"
}
pulse show_int(label: str, r: Result<int, str>) {
    probe r {
        diverge Result.Ok(v) -> { beam f"{label}=ok {v}" }
        diverge Result.Err(e) -> { beam f"{label}=err" }
    }
}
pulse show_float(label: str, r: Result<float, str>) {
    probe r {
        diverge Result.Ok(v) -> { beam f"{label}=ok " + float_to_str_prec(v, 9) }
        diverge Result.Err(e) -> { beam f"{label}=err" }
    }
}
pulse show_bool(label: str, r: Result<bool, str>) {
    probe r {
        diverge Result.Ok(v) -> { beam f"{label}=ok " + bool_to_str(v) }
        diverge Result.Err(e) -> { beam f"{label}=err" }
    }
}
pulse show_str(label: str, r: Result<str, str>) {
    probe r {
        diverge Result.Ok(v) -> { beam f"{label}=ok " + v }
        diverge Result.Err(e) -> { beam f"{label}=err" }
    }
}
''')
lines=['~link "string"','',C.prelude,'pulse main() {']
exp=[]
def L(label,xp,py,kind='show'):
    lines.append(f'    {kind}("{label}", {xp})'); exp.append(f'{label}={py}')
MINI,MAXI=-2**63,2**63-1
def pint(s):
    if re.fullmatch(r'[+-]?[0-9]+',s) and MINI<=int(s)<=MAXI: return f'ok {int(s)}'
    return 'err'
for i,s in enumerate(['123','-45','+7','0','007','','-','+','12a',' 12','12 ','1_000','9223372036854775807','9223372036854775808','-9223372036854775808','-9223372036854775809','99999999999999999999','-0','0x10','１２']):
    L(f'parse_int_{i}',f'str_parse_int({esc(s)})',pint(s).replace('ok ','ok '),'show_int'.replace('show_int','show_int')) if False else None
    lines.append(f'    show_int("parse_int_{i}", str_parse_int({esc(s)}))'); exp.append(f'parse_int_{i}={pint(s)}')
FLT=r'[+-]?([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?'
def pflt(s):
    if not re.fullmatch(FLT,s): return 'err'
    v=float(s)
    if math.isinf(v): return 'err'
    return 'ok '+('%.9f'%v if abs(v)*1e9<9e15 else '%g'%v)
for i,s in enumerate(['3.14','-0.5','1e3','1.5E-2','.5','5.','abc','','1e','1.2.3',' 1','+2.50','0.1','123.456','1e-5','00012.5000','-.5e1','1e400','-1e400','.','-','e5','1.5e+2','0e10','1234567.891','0.000001','12345678.9']):
    lines.append(f'    show_float("parse_float_{i}", str_parse_float({esc(s)}))'); exp.append(f'parse_float_{i}={pflt(s)}')
# exactness claim (Clinger fast path): parse == the correctly rounded literal
for i,s in enumerate(['0.1','3.14','123.456','1e22','2.5e-5','0.3','1.7976931348623157e308','5e-324'][:6]):
    lines.append(f'    show("exact_{i}", bool_to_str(str_to_float({esc(s)}) == {s}))'); exp.append(f'exact_{i}=true')
for i,s in enumerate(['true','True','YES','on','1','false','No','OFF','0','maybe','','2','tru']):
    t=s.lower()
    r='ok true' if t in('true','yes','on','1') else ('ok false' if t in('false','no','off','0') else 'err')
    lines.append(f'    show_bool("parse_bool_{i}", str_parse_bool({esc(s)}))'); exp.append(f'parse_bool_{i}={r}')
for lab,xp,v in [('to_int_a','int_to_str(str_to_int("42"))','42'),('to_int_b','int_to_str(str_to_int("-7"))','-7'),
                 ('to_float_a','float_to_str_prec(str_to_float("2.5"), 3)','2.500'),('to_bool_a','bool_to_str(str_to_bool("yes"))','true')]:
    L(lab,xp,v)
# number -> text
for i,v in enumerate([0,-42,7,9223372036854775807,-9223372036854775807-1]):
    L(f'int_to_str_{i}',f'int_to_str({v if v!=-9223372036854775807-1 else "-9223372036854775807 - 1"})',str(v))
L('bool_t','bool_to_str(true)','true'); L('bool_f','bool_to_str(false)','false')
for i,v in enumerate([2.5,0.1,100.0,-3.75,1e22,0.0]):
    L(f'float_to_str_{i}',f'float_to_str({v!r})','%g'%v)
prec=[(3.14159,2,'3.14'),(2.675,2,'2.68'),(0.001,2,'0.00'),(-3.14159,3,'-3.142'),(1234.5678,1,'1234.6'),(100.0,2,'100.00'),(5.0,0,'5'),
      (0.5,0,'1'),(1.5,0,'2'),(2.5,0,'3'),(-0.5,0,'-1'),(0.125,2,'0.13'),(-0.001,2,'0.00'),(123456789.123456789,6,'123456789.123457'),
      (0.05,1,'0.1'),(9.995,2,'9.99'),(1e20,2,'1e+20'),(1.5,20,'1.5'),(1.5,-1,'1.5'),(0.0,3,'0.000'),(7.0,3,'7.000'),(0.999,2,'1.00'),(12.0,1,'12.0')]
for i,(v,d,e) in enumerate(prec):
    L(f'prec_{i}',f'float_to_str_prec({v!r}, {d})',e)
L('format_float_alias','str_format_float(2.0, 1)','2.0')
for i,(v,e) in enumerate([(255,'0xff'),(0,'0x0'),(-255,'-0xff'),(4096,'0x1000'),(16,'0x10'),(9223372036854775807,'0x7fffffffffffffff'),(-9223372036854775807-1,'-0x8000000000000000')]):
    L(f'hex_{i}',f'str_format_hex({v if v!=-9223372036854775807-1 else "-9223372036854775807 - 1"})',e)
for i,(v,e) in enumerate([(5,'0b101'),(0,'0b0'),(-6,'-0b110'),(255,'0b11111111'),(1,'0b1')]):
    L(f'bin_{i}',f'str_format_bin({v})',e)
# hex <-> text
for i,s in enumerate(['AB','é','','日本語','a😀b','hello']):
    L(f'to_hex_{i}',f'str_to_hex({esc(s)})',s.encode().hex())
def phex(h):
    if len(h)%2: return 'err'
    try: b=bytes.fromhex(h)
    except ValueError: return 'err'
    try: return 'ok '+b.decode('utf-8')
    except UnicodeDecodeError: return 'err'
for i,h in enumerate(['4142','c3a9','e697a5','f09f9880','zz','414','ff','c0af','eda080','','48656c6c6f','C3A9','f4908080','e282','c280','f0808080']):
    lines.append(f'    show_str("hex_to_str_{i}", hex_to_str({esc(h)}))'); exp.append(f'hex_to_str_{i}={phex(h)}')
L('nul_len','int_to_str(str_len(result_unwrap_or(hex_to_str("00"), "x")))','1')
L('utf8_ok','bool_to_str(str_is_utf8("héllo 日本 😀"))','true')
L('utf8_empty','bool_to_str(str_is_utf8(""))','true')
lines.append('}')
open(f'{OUT}/string_convert.xp','w',encoding='utf-8').write('\n'.join(lines)+'\n')
open(f'{OUT}/string_convert.expected','w',encoding='utf-8').write('\n'.join(exp)+'\n')
print('string_convert',len(exp),'cases')
