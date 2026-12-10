# Regenerates tests/golden/stdlib/core_{cmp,default_clone_fmt,numeric}.{xp,expected}.
#   python3 tests/gen/gen_core_tests.py
# The .expected files are NOT produced by the compiler under test: Python is
# the oracle. Checked arithmetic is computed with Python big integers and the
# documented rules in library/core/core.xh (checked_* give None outside
# [-2^63, 2^63-1]; plain int arithmetic wraps). Integer division truncates
# toward zero. Floats print with the runtime's 6-significant-digit form,
# reproduced by Python's format(x, '.6g').
import os
OUT=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','golden','stdlib'))
os.makedirs(OUT,exist_ok=True)
MIN=-(1<<63); MAX=(1<<63)-1
def F(x):
    if x == 0: return '0'
    return format(x, '.6g')
def B(x): return 'true' if x else 'false'
def wrap(v):
    v &= (1<<64)-1
    return v-(1<<64) if v >= (1<<63) else v
def ck(v): return f'some {v}' if MIN <= v <= MAX else 'none'
def tdiv(a,b):
    q = abs(a)//abs(b)
    return -q if (a<0) != (b<0) else q

SHOW='''
pulse showi(label: str, v: int) { beam f"{label}={v}" }
pulse showf(label: str, v: float) { beam f"{label}={v}" }
pulse showb(label: str, v: bool) { beam f"{label}={v}" }
pulse shows(label: str, v: str) { beam f"{label}={v}" }
pulse showu(label: str, v: u64) { beam f"{label}={v}" }
pulse showo(label: str, o: Ordering) { beam f"{label}={fmt_ordering(o)}" }
pulse showoi(label: str, o: Option<int>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label}=some {v}" }
        diverge Option.None -> { beam f"{label}=none" }
    }
}
pulse showoo(label: str, o: Option<Ordering>) {
    probe o {
        diverge Option.Some(v) -> { beam f"{label}=some {fmt_ordering(v)}" }
        diverge Option.None -> { beam f"{label}=none" }
    }
}
'''

class Suite:
    def __init__(self,name,decls=''):
        self.name=name; self.cases=[]; self.decls=decls
    def add(self,stmt,expected=None):
        self.cases.append((stmt,expected))
    def beam(self,label,fn,expr,expected):
        self.add(f'{fn}("{label}", {expr})', f'{label}={expected}')
    def write(self):
        lines=['~link "core"','',SHOW,self.decls,'pulse main() {']
        exp=[]
        for stmt,expected in self.cases:
            lines.append(f'    {stmt}')
            if expected is not None: exp.append(expected)
        lines.append('}')
        open(f'{OUT}/{self.name}.xp','w',encoding='utf-8').write('\n'.join(lines)+'\n')
        open(f'{OUT}/{self.name}.expected','w',encoding='utf-8').write('\n'.join(exp)+'\n')
        print(self.name,len(self.cases),'cases')

def ordr(a,b): return 'Less' if a<b else ('Greater' if a>b else 'Equal')

# ---------------------------------------------------------------- cmp
S=Suite('core_cmp','''
pulse lt_of<T: Cmp>(a: T, b: T) -> bool { return a.lt(b) }
pulse ge_of<T: Cmp>(a: T, b: T) -> bool { return a.ge(b) }
''')
for lab,a,b in [('i1',3,5),('i2',5,3),('i3',4,4),('i4',-7,-2),('i5',MIN,MAX),('i6',0,-1)]:
    S.beam('cmp_int_'+lab,'showo',f'cmp_int({a}, {b})',ordr(a,b))
for lab,a,b in [('f1',1.5,2.5),('f2',2.5,1.5),('f3',3.25,3.25),('f4',-1.5,0.5),('f5',1e300,-1e300)]:
    S.beam('cmp_float_'+lab,'showo',f'cmp_float({a!r}, {b!r})',ordr(a,b))
    S.add(f'atom pc_{lab} = partial_cmp_float({a!r}, {b!r})')
    S.beam('pcmp_'+lab,'showoo',f'pc_{lab}','some '+ordr(a,b))
for lab,a,b in [('s1','apple','pear'),('s2','pear','apple'),('s3','fig','fig'),('s4','','a'),('s5','abc','abd'),('s6','Z','a')]:
    S.beam('cmp_str_'+lab,'showo',f'cmp_str("{a}", "{b}")',ordr(a,b))
S.add('atom nanv = 0.0 / 0.0')
S.add('atom pc_nan1 = partial_cmp_float(nanv, 1.0)')
S.beam('pcmp_nan_left','showoo','pc_nan1','none')
S.add('atom pc_nan2 = partial_cmp_float(1.0, nanv)')
S.beam('pcmp_nan_right','showoo','pc_nan2','none')
for lab,a,b,fn in [('imin',3,5,'min_int'),('imax',3,5,'max_int'),('imin2',-4,-9,'min_int'),('imax2',-4,-9,'max_int')]:
    S.beam(lab,'showi',f'{fn}({a}, {b})', min(a,b) if fn=='min_int' else max(a,b))
for lab,v,lo,hi in [('clamp1',5,1,10),('clamp2',-5,1,10),('clamp3',50,1,10),('clamp4',1,1,10)]:
    S.beam(lab,'showi',f'clamp_int({v}, {lo}, {hi})', min(max(v,lo),hi))
for lab,a,b in [('fmin',1.5,2.5),('fmax',1.5,2.5),('fmin2',-0.5,0.25),('fmax2',-0.5,0.25)]:
    fn = 'min_float' if 'min' in lab else 'max_float'
    S.beam(lab,'showf',f'{fn}({a!r}, {b!r})',F(min(a,b) if fn=='min_float' else max(a,b)))
S.beam('fmin_nan','showf','min_float(nanv, 2.0)','2')
S.beam('fmax_nan','showf','max_float(2.0, nanv)','2')
S.beam('fmin_nan2','showb','min_float(nanv, nanv) != min_float(nanv, nanv)','true')
for lab,a,b in [('smin','pear','apple'),('smax','pear','apple'),('smin2','a','')]:
    fn = 'min_str' if 'min' in lab else 'max_str'
    S.beam(lab,'shows',f'{fn}("{a}", "{b}")', min(a,b) if fn=='min_str' else max(a,b))
for lab,a,b in [('gmin_i',7,3),('gmax_i',7,3),('gmin_i2',-1,-1),('gmax_f',1.5,2.5),('gmin_f',1.5,2.5)]:
    fn = 'min_of' if 'min' in lab else 'max_of'
    if lab.endswith('_f'):
        S.beam(lab,'showf',f'{fn}({a!r}, {b!r})',F(min(a,b) if fn=='min_of' else max(a,b)))
    else:
        S.beam(lab,'showi',f'{fn}({a}, {b})',min(a,b) if fn=='min_of' else max(a,b))
for lab,a,b in [('gmin_s','pear','apple'),('gmax_s','pear','apple')]:
    fn = 'min_of' if 'min' in lab else 'max_of'
    S.beam(lab,'shows',f'{fn}("{a}", "{b}")',min(a,b) if fn=='min_of' else max(a,b))
for lab,a,b in [('lt_i',2,5),('lt_i2',5,2),('ge_i',5,5),('lt_s','a','b'),('ge_s','a','b'),('lt_f',1.5,2.5)]:
    fn = 'lt_of' if lab.startswith('lt') else 'ge_of'
    if lab.endswith('_f'):
        S.beam(lab,'showb',f'{fn}({a!r}, {b!r})',B(a<b if fn=='lt_of' else a>=b))
    elif lab.endswith('_s'):
        S.beam(lab,'showb',f'{fn}("{a}", "{b}")',B(a<b if fn=='lt_of' else a>=b))
    else:
        S.beam(lab,'showb',f'{fn}({a}, {b})',B(a<b if fn=='lt_of' else a>=b))
S.beam('rev_less','showo','ordering_reverse(Ordering.Less)','Greater')
S.beam('rev_eq','showo','ordering_reverse(Ordering.Equal)','Equal')
S.beam('rev_greater','showo','ordering_reverse(Ordering.Greater)','Less')
S.beam('is_less','showb','ordering_is_less(Ordering.Less)','true')
S.beam('is_equal','showb','ordering_is_equal(Ordering.Greater)','false')
S.beam('is_greater','showb','ordering_is_greater(Ordering.Greater)','true')
S.write()

# ------------------------------------------------- default / clone / fmt
S=Suite('core_default_clone_fmt')
S.beam('def_int','showi','default_of(41)','0')
S.beam('def_float','showf','default_of(1.5)','0')
S.beam('def_bool','showb','default_of(true)','false')
S.add('atom ds = default_of("x")')
S.beam('def_str_len','showi','ds.len()','0')
S.add("atom zc: char = 'z'")
S.add('atom dc = default_of(zc)')
S.beam('def_char_nul','showb',"dc == '\\0'",'true')
S.add('atom uv: u64 = 5u64')
S.beam('def_u64','showu','default_of(uv)','0')
S.add("atom dcx = default_of<char>('q')")
S.beam('def_char_explicit','showb',"dcx == '\\0'",'true')
S.beam('clone_int','showi','clone_of(99)','99')
S.beam('clone_float','showf','clone_of(2.5)','2.5')
S.beam('clone_bool','showb','clone_of(true)','true')
S.beam('clone_str','shows','clone_of("hi")','hi')
S.beam('clone_u64','showu','clone_of(7u64)','7')
S.beam('fmt_int','shows','fmt_int(-42)','-42')
S.beam('fmt_int_max','shows',f'fmt_int({MAX})',str(MAX))
S.beam('fmt_float','shows','fmt_float(1.5)','1.5')
S.beam('fmt_bool','shows','fmt_bool(true)','true')
S.beam('fmt_char','shows',"fmt_char('x')",'x')
S.beam('fmt_str','shows','fmt_str("plain")','plain')
S.beam('fmt_debug_str','shows','fmt_debug_str("hi")','"hi"')
S.beam('fmt_ordering','shows','fmt_ordering(Ordering.Less)','Less')
S.beam('fmt_of_int','shows','fmt_of(-7)','-7')
S.beam('fmt_of_float','shows','fmt_of(2.5)','2.5')
S.beam('fmt_of_bool','shows','fmt_of(false)','false')
S.beam('fmt_of_str','shows','fmt_of("yo")','yo')
S.beam('fmt_of_u64','shows','fmt_of(9u64)','9')
S.beam('debug_of_int','shows','debug_of(3)','3')
S.beam('debug_of_str','shows','debug_of("q")','"q"')
S.beam('debug_of_bool','shows','debug_of(true)','true')
S.write()

# ------------------------------------------------------------- numeric
S=Suite('core_numeric')
for lab,x in [('abs1',-5),('abs2',5),('abs3',0),('abs_min',MIN),('abs_max',MAX)]:
    S.beam(lab,'showi',f'abs_int({x})',wrap(abs(x)) if x!=MIN else MIN)
for lab,x in [('sign1',-9),('sign2',0),('sign3',42)]:
    S.beam(lab,'showi',f'sign_int({x})',-1 if x<0 else (1 if x>0 else 0))
S.beam('absf1','showf','abs_float(-1.5)','1.5')
S.beam('absf2','showf','abs_float(2.25)','2.25')
for lab,b,e in [('pow1',2,10),('pow2',3,0),('pow3',0,0),('pow4',0,5),('pow5',-2,3),('pow6',-2,4),('pow7',5,1),('pow8',1,999),('pow9',2,63),('pow10',10,18)]:
    S.beam(lab,'showi',f'pow_int({b}, {e})',wrap(pow(b,e)))
VALS=[MIN,MIN+1,-1000000007,-3,-1,0,1,3,1000000007,3037000499,MAX-1,MAX]
def xs(v): return str(v)
n=0
for a in VALS:
    for b in VALS:
        n+=1
        S.add(f'atom ca{n} = checked_add_int({xs(a)}, {xs(b)})')
        S.beam(f'add_{n}','showoi',f'ca{n}',ck(a+b))
        S.add(f'atom cs{n} = checked_sub_int({xs(a)}, {xs(b)})')
        S.beam(f'sub_{n}','showoi',f'cs{n}',ck(a-b))
        S.add(f'atom cm{n} = checked_mul_int({xs(a)}, {xs(b)})')
        S.beam(f'mul_{n}','showoi',f'cm{n}',ck(a*b))
        if b==0:
            exp='none'
        elif a==MIN and b==-1:
            exp='none'
        else:
            exp=ck(tdiv(a,b))
        S.add(f'atom cd{n} = checked_div_int({xs(a)}, {xs(b)})')
        S.beam(f'div_{n}','showoi',f'cd{n}',exp)
for lab,x in [('neg1',5),('neg2',-5),('neg3',0),('neg_min',MIN),('neg_max',MAX)]:
    S.add(f'atom cn_{lab} = checked_neg_int({x})')
    S.beam('cneg_'+lab,'showoi',f'cn_{lab}',ck(-x))
    S.add(f'atom cb_{lab} = checked_abs_int({x})')
    S.beam('cabs_'+lab,'showoi',f'cb_{lab}',ck(abs(x)))
for lab,b,e in [('cpow1',2,62),('cpow2',2,63),('cpow3',-2,63),('cpow4',-2,64),('cpow5',10,18),('cpow6',10,19),('cpow7',0,0),('cpow8',0,5),('cpow9',-1,100),('cpow10',-1,101),('cpow11',3,-1),('cpow12',1,1000000),('cpow13',-3,3)]:
    S.add(f'atom cp_{lab} = checked_pow_int({b}, {e})')
    S.beam(lab,'showoi',f'cp_{lab}',ck(pow(b,e)) if e>=0 else 'none')
S.write()
print('done')
