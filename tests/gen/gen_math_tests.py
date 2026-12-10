# Regenerates tests/golden/stdlib/math_{libm,int,stats,rng,vec}.{xp,expected}.
#   python3 tests/gen/gen_math_tests.py
# The .expected files are NOT produced by the compiler under test: Python is
# the oracle. libm functions use Python's math module (the same C library the
# compiled programs call through extern "C"); the XPhage-source functions are
# reimplemented here from the formulas documented in library/math/math.xh
# (population statistics, splitmix64, the arc4random-style rejection sampler,
# Box-Muller). Floats are compared through the runtime's own printed form:
# both `beam` and f-strings print a float with the C++ default 6-significant-
# digit format, which Python's format(x, '.6g') reproduces exactly for the
# values used here (verified against all three backends).
import os, math
OUT=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','golden','stdlib'))
os.makedirs(OUT,exist_ok=True)

def F(x):  # float -> the exact text every backend prints for it
    if x == 0: return '0'          # also normalises -0.0; tests avoid -0 anyway
    return format(x, '.6g')
def B(x): return 'true' if x else 'false'
M64=(1<<64)-1
def i64(u):  # reinterpret a u64 bit pattern as a signed int
    u&=M64
    return u-(1<<64) if u>=(1<<63) else u

SHOW='''
pulse showf(label: str, v: float) { beam f"{label}={v}" }
pulse showi(label: str, v: int) { beam f"{label}={v}" }
pulse showb(label: str, v: bool) { beam f"{label}={v}" }
pulse showu(label: str, v: u64) { beam f"{label}={v}" }
'''

class Suite:
    def __init__(self,name,prelude=SHOW,decls=''):
        self.name=name; self.cases=[]; self.prelude=prelude; self.decls=decls
    def add(self,label,stmt,expected):
        self.cases.append((label,stmt,expected))
    def beam(self,label,fn,expr,expected):
        self.add(label,f'{fn}("{label}", {expr})',f'{label}={expected}')
    def write(self):
        lines=['~link "math"','',self.prelude,self.decls,'pulse main() {']
        exp=[]
        for label,stmt,expected in self.cases:
            lines.append(f'    {stmt}')
            if expected is not None: exp.append(expected)
        lines.append('}')
        open(f'{OUT}/{self.name}.xp','w',encoding='utf-8').write('\n'.join(lines)+'\n')
        open(f'{OUT}/{self.name}.expected','w',encoding='utf-8').write('\n'.join(exp)+'\n')
        print(self.name,len(self.cases),'cases')

# ------------------------------------------------------------------ libm
S=Suite('math_libm')
for lab,x in [('sqrt2',2.0),('sqrt16',16.0),('sqrt0',0.0),('sqrt_big',1e12),('sqrt_frac',0.25)]:
    S.beam(lab,'showf',f'sqrt({x!r})',F(math.sqrt(x)))
for lab,x in [('cbrt27',27.0),('cbrt_neg8',-8.0),('cbrt2',2.0)]:
    S.beam(lab,'showf',f'cbrt({x!r})',F(math.cbrt(x)))
for lab,b,e in [('pow_2_10',2.0,10.0),('pow_9_half',9.0,0.5),('pow_2_neg1',2.0,-1.0),('pow_5_0',5.0,0.0),('pow_125_third',125.0,1.0/3.0)]:
    S.beam(lab,'showf',f'pow({b!r}, {e!r})',F(math.pow(b,e)))
for lab,xpname,fn,x in [('exp1','exp',math.exp,1.0),('exp0','exp',math.exp,0.0),('exp_neg','exp',math.exp,-2.5),
                 ('log_e','log',math.log,math.e),('log_10','log',math.log,10.0),('log_small','log',math.log,0.001),
                 ('log2_1024','log2',math.log2,1024.0),('log2_3','log2',math.log2,3.0),
                 ('log10_1000','log10',math.log10,1000.0),('log10_7','log10',math.log10,7.0),
                 ('sinh1','sinh',math.sinh,1.0),('cosh1','cosh',math.cosh,1.0),('tanh1','tanh',math.tanh,1.0),('tanh_neg','tanh',math.tanh,-0.75)]:
    S.beam(lab,'showf',f'{xpname}({x!r})',F(fn(x)))
S.beam('exp2_10','showf','exp2(10.0)',F(math.ldexp(1.0,10)))
for lab,x in [('floor_pos',3.7),('floor_neg',-3.7),('floor_int',5.0),
              ('ceil_pos',3.2),('ceil_neg',-3.2),('ceil_int',5.0),
              ('trunc_pos',3.9),('trunc_neg',-3.9)]:
    fn={'floor':math.floor,'ceil':math.ceil,'trunc':math.trunc}[lab.split('_')[0]]
    S.beam(lab,'showf',f'{lab.split("_")[0]}({x!r})',F(float(fn(x))))
def round_half_away(x):
    return float(math.floor(x+0.5) if x>=0 else math.ceil(x-0.5))
for lab,x in [('round_half_pos',2.5),('round_half_neg',-2.5),('round_down',2.4),('round_up',2.6),('round_neg',-2.6)]:
    S.beam(lab,'showf',f'round({x!r})',F(round_half_away(x)))
PI=math.pi
for lab,fn,x in [('sin_0',math.sin,0.0),('sin_pi6',math.sin,PI/6),('sin_pi2',math.sin,PI/2),('sin_1',math.sin,1.0),
                 ('cos_0',math.cos,0.0),('cos_pi3',math.cos,PI/3),('cos_pi',math.cos,PI),('cos_2',math.cos,2.0),
                 ('tan_pi4',math.tan,PI/4),('tan_neg',math.tan,-0.5),
                 ('asin_half',math.asin,0.5),('asin_neg',math.asin,-0.25),('acos_half',math.acos,0.5),
                 ('atan_1',math.atan,1.0),('atan_big',math.atan,100.0)]:
    S.beam(lab,'showf',f'{lab.split("_")[0]}({x!r})',F(fn(x)))
S.beam('atan2_1_2','showf','atan2(1.0, 2.0)',F(math.atan2(1.0,2.0)))
S.beam('atan2_neg','showf','atan2(-1.0, -2.0)',F(math.atan2(-1.0,-2.0)))
# float helpers written in XPhage
for lab,x in [('abs_neg',-8.5),('abs_pos',3.25),('abs_zero',0.0)]:
    S.beam(lab,'showf',f'abs({x!r})',F(abs(x)))
for lab,x in [('sign_neg',-8.5),('sign_zero',0.0),('sign_pos',42.0)]:
    S.beam(lab,'showf',f'sign({x!r})',F(float((x>0)-(x<0))))
for lab,x in [('fract_pos',1.25),('fract_neg',-1.25),('fract_int',3.0)]:
    S.beam(lab,'showf',f'fract({x!r})',F(x-math.trunc(x)))
S.beam('to_rad_180','showf','to_rad(180.0)',F(180.0*(PI/180.0)))
S.beam('to_rad_45','showf','to_rad(45.0)',F(45.0*(PI/180.0)))
S.beam('to_deg_pi','showf',f'to_deg({PI!r})',F(PI*(180.0/PI)))
S.beam('to_deg_1','showf','to_deg(1.0)',F(1.0*(180.0/PI)))
# constants (PI here is the module's own atom, whose literal matches math.pi's double)
S.beam('const_pi','showf','PI',F(PI))
S.beam('const_e','showf','E',F(math.e))
S.beam('const_tau','showf','TAU',F(2*PI))
S.beam('const_phi','showf','PHI',F((1+math.sqrt(5))/2))
# interpolation, formulas mirrored from math.xh
def clampf(v,lo,hi): return lo if v<lo else (hi if v>hi else v)
def lerp(a,b,t): return a+(b-a)*t
def smoothstep(e0,e1,x):
    t=clampf((x-e0)/(e1-e0),0.0,1.0); return t*t*(3.0-2.0*t)
def smootherstep(e0,e1,x):
    t=clampf((x-e0)/(e1-e0),0.0,1.0); return t*t*t*(t*(t*6.0-15.0)+10.0)
def map_range(v,a,b,c,d): return c+(v-a)*(d-c)/(b-a)
def bezier3(p0,p1,p2,t):
    u=1.0-t; return u*u*p0+2.0*u*t*p1+t*t*p2
def bezier4(p0,p1,p2,p3,t):
    u=1.0-t; return u*u*u*p0+3.0*u*u*t*p1+3.0*u*t*t*p2+t*t*t*p3
S.beam('lerp_mid','showf','lerp(0.0, 10.0, 0.25)',F(lerp(0.0,10.0,0.25)))
S.beam('lerp_end','showf','lerp(2.0, 3.0, 1.0)',F(lerp(2.0,3.0,1.0)))
S.beam('lerp_extrap','showf','lerp(0.0, 1.0, 1.5)',F(lerp(0.0,1.0,1.5)))
S.beam('lerp_clamp_over','showf','lerp_clamp(0.0, 10.0, 2.0)',F(lerp(0.0,10.0,clampf(2.0,0.0,1.0))))
S.beam('lerp_clamp_under','showf','lerp_clamp(0.0, 10.0, -1.0)',F(lerp(0.0,10.0,clampf(-1.0,0.0,1.0))))
S.beam('smooth_mid','showf','smoothstep(0.0, 1.0, 0.5)',F(smoothstep(0.0,1.0,0.5)))
S.beam('smooth_q','showf','smoothstep(0.0, 2.0, 0.5)',F(smoothstep(0.0,2.0,0.5)))
S.beam('smooth_lo','showf','smoothstep(1.0, 3.0, 0.0)',F(smoothstep(1.0,3.0,0.0)))
S.beam('smooth_hi','showf','smoothstep(1.0, 3.0, 9.0)',F(smoothstep(1.0,3.0,9.0)))
S.beam('smoother_mid','showf','smootherstep(0.0, 1.0, 0.5)',F(smootherstep(0.0,1.0,0.5)))
S.beam('smoother_q','showf','smootherstep(0.0, 1.0, 0.25)',F(smootherstep(0.0,1.0,0.25)))
S.beam('map_mid','showf','map_range(5.0, 0.0, 10.0, 0.0, 100.0)',F(map_range(5.0,0.0,10.0,0.0,100.0)))
S.beam('map_rev','showf','map_range(0.25, 0.0, 1.0, 100.0, 0.0)',F(map_range(0.25,0.0,1.0,100.0,0.0)))
S.beam('bez3_mid','showf','bezier3(0.0, 1.0, 2.0, 0.5)',F(bezier3(0.0,1.0,2.0,0.5)))
S.beam('bez3_q','showf','bezier3(1.0, 2.0, 4.0, 0.25)',F(bezier3(1.0,2.0,4.0,0.25)))
S.beam('bez4_mid','showf','bezier4(0.0, 1.0, 2.0, 3.0, 0.5)',F(bezier4(0.0,1.0,2.0,3.0,0.5)))
S.beam('bez4_end','showf','bezier4(1.0, 1.0, 1.0, 9.0, 1.0)',F(bezier4(1.0,1.0,1.0,9.0,1.0)))
S.write()

# ------------------------------------------------------------------ integers
S=Suite('math_int')
for lab,a,b in [('min_pos',3,7),('min_neg',-4,2),('min_eq',5,5)]:
    S.beam(lab,'showi',f'min({a}, {b})',str(min(a,b)))
for lab,a,b in [('max_pos',3,7),('max_neg',-4,-9)]:
    S.beam(lab,'showi',f'max({a}, {b})',str(max(a,b)))
for lab,v,lo,hi in [('clamp_in',5,0,10),('clamp_lo',-3,0,10),('clamp_hi',99,0,10)]:
    S.beam(lab,'showi',f'clamp({v}, {lo}, {hi})',str(max(lo,min(v,hi))))
for lab,a,b in [('minf_a',2.5,1.5),('minf_neg',-1.5,-2.5)]:
    S.beam(lab,'showf',f'minf({a!r}, {b!r})',F(min(a,b)))
for lab,a,b in [('maxf_a',2.5,1.5),('maxf_neg',-1.5,-2.5)]:
    S.beam(lab,'showf',f'maxf({a!r}, {b!r})',F(max(a,b)))
for lab,v,lo,hi in [('clampf_in',0.5,0.0,1.0),('clampf_lo',-2.0,0.0,1.0),('clampf_hi',2.0,0.0,1.0)]:
    S.beam(lab,'showf',f'clampf({v!r}, {lo!r}, {hi!r})',F(clampf(v,lo,hi)))
for lab,a,b in [('gcd_a',12,18),('gcd_neg',-12,18),('gcd_zero',0,5),('gcd_00',0,0),('gcd_coprime',17,5),('gcd_big',1071,462)]:
    S.beam(lab,'showi',f'gcd({a}, {b})',str(math.gcd(a,b)))
for lab,a,b in [('lcm_a',4,6),('lcm_neg',-4,6),('lcm_zero',0,5),('lcm_coprime',3,7),('lcm_same',6,6)]:
    S.beam(lab,'showi',f'lcm({a}, {b})',str(math.lcm(a,b)))
def popcount(n): return bin(n & M64).count('1')
def clz(n):
    u=n & M64
    return 64 if u==0 else 64-u.bit_length()
def ctz(n):
    u=n & M64
    if u==0: return 64
    c=0
    while (u>>c)&1==0: c+=1
    return c
def bitrev(n):
    u=n & M64; r=0
    for _ in range(64):
        r=(r<<1)|(u&1); u>>=1
    return i64(r)
for lab,n in [('bc_255',255),('bc_0',0),('bc_neg1',-1),('bc_neg256',-256),('bc_one',1)]:
    S.beam(lab,'showi',f'bit_count({n})',str(popcount(n)))
for lab,n in [('clz_1',1),('clz_0',0),('clz_neg1',-1),('clz_256',256),('clz_neg256',-256)]:
    S.beam(lab,'showi',f'bit_leading_zeros({n})',str(clz(n)))
for lab,n in [('ctz_1',1),('ctz_0',0),('ctz_neg1',-1),('ctz_256',256),('ctz_neg256',-256),('ctz_12',12)]:
    S.beam(lab,'showi',f'bit_trailing_zeros({n})',str(ctz(n)))
for lab,n in [('br_1',1),('br_0',0),('br_neg1',-1),('br_2',2),('br_255',255)]:
    S.beam(lab,'showi',f'bit_reverse({n})',str(bitrev(n)))
for lab,n in [('pow2_1',1),('pow2_16',16),('pow2_18',18),('pow2_0',0),('pow2_neg',-2)]:
    S.beam(lab,'showb',f'is_power_of_two({n})',B(n>0 and (n&(n-1))==0))
for lab,n in [('np2_0',0),('np2_1',1),('np2_2',2),('np2_3',3),('np2_17',17),('np2_1000',1000),('np2_neg',-5)]:
    def np2(n):
        if n<=1: return 1
        p=1
        while p<n: p<<=1
        return p
    S.beam(lab,'showi',f'next_power_of_two({n})',str(np2(n)))
S.write()

# ------------------------------------------------------------------ statistics
SHOWSTATS=SHOW+'''
pulse showo(label: str, o: Option<float>) { beam f"{label}={option_unwrap_or(o, -999.0)}" }
pulse shown(label: str, o: Option<float>) { beam f"{label}={option_is_none(o)}" }
'''
S=Suite('math_stats',prelude=SHOWSTATS)
def vec_decl(name,vals):
    lines=[f'atom {name}: Vec<float> = spawn Vec<float> {{ }}']
    for v in vals: lines.append(f'{name}.push({v!r})')
    return '\n    '.join(lines)
def stats_block(tag,vals):
    srt=sorted(vals)
    n=len(vals)
    mean=sum(vals)/n
    var=sum((x-mean)**2 for x in vals)/n
    med=srt[n//2] if n%2==1 else (srt[n//2-1]+srt[n//2])/2.0
    S.add(f'{tag}_decl',vec_decl(f'v_{tag}',vals),None)
    for fn,py in [('sum',sum(vals)),('mean',mean),('min',min(vals)),('max',max(vals)),
                  ('variance',var),('stddev',math.sqrt(var)),('median',med)]:
        S.beam(f'{tag}_{fn}','showo',f'stat_{fn}(v_{tag})',F(py))
# textbook set: mean 5, population variance 4, stddev 2, median 4.5
stats_block('textbook',[2.0,4.0,4.0,4.0,5.0,5.0,7.0,9.0])
stats_block('frac',[-1.5,0.5,2.25])
stats_block('single',[42.5])
stats_block('dups',[5.0,1.0,3.0,3.0])
# empty: everything is None, never 0
S.add('empty_decl',vec_decl('v_empty',[]),None)
for fn in ['sum','mean','min','max','variance','stddev','median']:
    S.beam(f'empty_{fn}','shown',f'stat_{fn}(v_empty)','true')
# drop the SKIP placeholder lines from the expected output
S.write()

# ------------------------------------------------------------------ random
def splitmix(state):
    state=(state+11400714819323198485)&M64
    z=state
    z=((z^(z>>30))*13787848793156543929)&M64
    z=((z^(z>>27))*10723151780598845931)&M64
    return state,(z^(z>>31))&M64
class PyRng:
    def __init__(self,seed): self.state=seed&M64
    def next_u64(self):
        self.state,z=splitmix(self.state); return z
    def float(self):
        return (self.next_u64()>>11)*(1.0/9007199254740992.0)
    def int(self,lo,hi):
        range_u=(hi-lo)+1
        threshold=((1<<64)-range_u)%range_u
        while True:
            x=self.next_u64()
            if x>=threshold: return lo+x%range_u
    def bool(self):
        return (self.next_u64()>>63)==1
    def float_range(self,lo,hi):
        return lo+self.float()*(hi-lo)
    def gaussian(self,mean,std):
        u1=self.float(); u2=self.float()
        if u1<=0.0: u1=1.0/9007199254740992.0
        return mean+std*math.sqrt(-2.0*math.log(u1))*math.cos(2*math.pi*u2)

S=Suite('math_rng')
# sequence from one generator, drawn in order
r=PyRng(42)
seq=[r.next_u64() for _ in range(5)]
S.add('seq_decl','atom g: Rng = rng_new(42u64)',None)
for i,v in enumerate(seq):
    S.beam(f'seq_{i}','showu','rng_next_u64(g)',str(v))
S.beam('seq_state','showu','g.state',str(r.state))
r=PyRng(0)
S.add('seed0_decl','atom g0: Rng = rng_new(0u64)',None)
for i in range(3):
    S.beam(f'seed0_{i}','showu','rng_next_u64(g0)',str(r.next_u64()))
r=PyRng(42)
S.add('mix_decl','atom gm: Rng = rng_new(42u64)',None)
for i in range(4):
    S.beam(f'rfloat_{i}','showf','rng_float(gm)',F(r.float()))
for i in range(6):
    S.beam(f'rint16_{i}','showi','rng_int(gm, 1, 6)',str(r.int(1,6)))
for i in range(4):
    S.beam(f'rint_range_{i}','showi','rng_int(gm, -5, 5)',str(r.int(-5,5)))
for i in range(4):
    S.beam(f'rbool_{i}','showb','rng_bool(gm)',B(r.bool()))
for i in range(3):
    S.beam(f'rfrange_{i}','showf','rng_float_range(gm, 10.0, 20.0)',F(r.float_range(10.0,20.0)))
for i in range(3):
    S.beam(f'rgauss_{i}','showf','rng_gaussian(gm, 0.0, 1.0)',F(r.gaussian(0.0,1.0)))
S.beam('rgauss_m','showf','rng_gaussian(gm, 100.0, 15.0)',F(r.gaussian(100.0,15.0)))
S.write()

# ------------------------------------------------------------------ Vec2 / Vec3
S=Suite('math_vec')
def v2(lab,expr,val): S.beam(lab,'showf',expr,F(val))
def v2p(lab,expr,x,y):
    S.add(lab+'_decl',f'atom t_{lab} = {expr}',None)
    S.beam(lab+'_x','showf',f't_{lab}.x',F(x))
    S.beam(lab+'_y','showf',f't_{lab}.y',F(y))
def v3p(lab,expr,x,y,z):
    S.add(lab+'_decl',f'atom t_{lab} = {expr}',None)
    S.beam(lab+'_x','showf',f't_{lab}.x',F(x))
    S.beam(lab+'_y','showf',f't_{lab}.y',F(y))
    S.beam(lab+'_z','showf',f't_{lab}.z',F(z))
A2='spawn Vec2 { x: 3.0, y: 4.0 }'
B2='spawn Vec2 { x: 1.0, y: 2.0 }'
v2p('v2add',f'vec2_add({A2}, {B2})',4.0,6.0)
v2p('v2sub',f'vec2_sub({A2}, {B2})',2.0,2.0)
v2p('v2scale',f'vec2_scale({A2}, 2.0)',6.0,8.0)
v2('v2dot',f'vec2_dot({A2}, {B2})',3.0+8.0)
v2('v2len',f'vec2_length({A2})',5.0)
v2('v2lensq',f'vec2_length_sq({A2})',25.0)
v2p('v2norm',f'vec2_normalize({A2})',0.6,0.8)
v2p('v2norm0','vec2_normalize(spawn Vec2 { x: 0.0, y: 0.0 })',0.0,0.0)
v2p('v2lerp',f'vec2_lerp({A2}, {B2}, 0.5)',2.0,3.0)
v2('v2dist',f'vec2_distance({A2}, {B2})',math.sqrt(8.0))
v2p('v2perp',f'vec2_perp({A2})',-4.0,3.0)
v2('v2angle',f'vec2_angle({B2})',math.atan2(2.0,1.0))
A3='spawn Vec3 { x: 1.0, y: 2.0, z: 3.0 }'
B3='spawn Vec3 { x: 4.0, y: 5.0, z: 6.0 }'
v3p('v3add',f'vec3_add({A3}, {B3})',5.0,7.0,9.0)
v3p('v3sub',f'vec3_sub({B3}, {A3})',3.0,3.0,3.0)
v3p('v3scale',f'vec3_scale({A3}, -1.0)',-1.0,-2.0,-3.0)
v2('v3dot',f'vec3_dot({A3}, {B3})',4.0+10.0+18.0)
v3p('v3cross','vec3_cross(spawn Vec3 { x: 1.0, y: 0.0, z: 0.0 }, spawn Vec3 { x: 0.0, y: 1.0, z: 0.0 })',0.0,0.0,1.0)
v3p('v3cross2',f'vec3_cross({A3}, {B3})',2.0*6.0-3.0*5.0,3.0*4.0-1.0*6.0,1.0*5.0-2.0*4.0)
v2('v3len','vec3_length(spawn Vec3 { x: 2.0, y: 3.0, z: 6.0 })',7.0)
v3p('v3norm','vec3_normalize(spawn Vec3 { x: 0.0, y: 3.0, z: 4.0 })',0.0,0.6,0.8)
v3p('v3norm0','vec3_normalize(spawn Vec3 { x: 0.0, y: 0.0, z: 0.0 })',0.0,0.0,0.0)
v3p('v3lerp',f'vec3_lerp({A3}, {B3}, 0.5)',2.5,3.5,4.5)
v2('v3dist',f'vec3_distance({A3}, {B3})',math.sqrt(27.0))
v3p('v3reflect','vec3_reflect(spawn Vec3 { x: 1.0, y: -1.0, z: 0.0 }, spawn Vec3 { x: 0.0, y: 1.0, z: 0.0 })',1.0,1.0,0.0)
v3p('v3refract','vec3_refract(spawn Vec3 { x: 0.0, y: -1.0, z: 0.0 }, spawn Vec3 { x: 0.0, y: 1.0, z: 0.0 }, 0.5)',0.0,-1.0,0.0)
s45=math.sin(math.pi/4); c45=math.cos(math.pi/4)
v3p('v3refract_bend',f'vec3_refract(spawn Vec3 {{ x: {s45!r}, y: {-c45!r}, z: 0.0 }}, spawn Vec3 {{ x: 0.0, y: 1.0, z: 0.0 }}, 0.6666666666666666)',
    0.6666666666666666*s45, -math.sqrt(1-(0.6666666666666666*s45)**2), 0.0)
v3p('v3refract_tir','vec3_refract(spawn Vec3 { x: 0.8, y: -0.6, z: 0.0 }, spawn Vec3 { x: 0.0, y: 1.0, z: 0.0 }, 2.0)',0.0,0.0,0.0)
S.write()
print('done')
