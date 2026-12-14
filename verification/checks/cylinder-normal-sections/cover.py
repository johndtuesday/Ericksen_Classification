"""Certify every closed point of a cylinder line over the algebraic closure of a residue field."""
import argparse, contextlib, io, json
import flint
import local,attachment
class El:
    __slots__=('v',)
    def __init__(self,x):self.v=x.v if isinstance(x,El) else x if isinstance(x,flint.fq_default) else field(x)
    def __bool__(self):return not self.v.is_zero()
    def __neg__(self):return El(-self.v)
    def __add__(self,o):return El(self.v+El(o).v)
    __radd__=__add__
    def __sub__(self,o):return El(self.v-El(o).v)
    def __rsub__(self,o):return El(El(o).v-self.v)
    def __mul__(self,o):return El(self.v*El(o).v)
    __rmul__=__mul__
    def __truediv__(self,o):return El(self.v/El(o).v)
    def __rtruediv__(self,o):return El(El(o).v/self.v)
    def __repr__(self):return str(self.v)

def cover(s,u,p):
    global field
    local.init(p);local.bad={};raw=local.make_raw(s,u,p,4)
    ans=local.calc(raw,local.Fr(local.pp([0,1])),local.Fr,4)
    assert ans
    fac=local.bad.copy()
    print('generic pivot set:',len(fac),'irreducible factors, total degree',sum(len(x)-1 for x in fac.values()),flush=True)
    unresolved=[]
    for st,co in fac.items():
        d=[int(x) for x in co];F=flint.fmpz_mod_poly_ctx(p)(d)
        field=flint.fq_default_ctx(modulus=F)
        a=El(field.gen()) if len(d)>2 else El(-d[0]*pow(d[1],-1,p)%p)
        def conv(poly):
            # fq_default_ctx may use its generator convention in degree one; evaluate there by Horner.
            if len(d)>2:return El(field([int(c) for c in poly.coeffs()]))
            return El(int(poly(int(a.v))))
        with contextlib.redirect_stdout(io.StringIO()):
            worked=local.calc(raw,a,conv,4)
        reading='binary'
        if not worked and len(d)==2:
            attachment.P=p
            with contextlib.redirect_stdout(io.StringIO()):
                h,t=attachment.test(s,u,int(a.v),4)
            worked=(h+t)[-1]==0;reading='full jet '+str(h+t)
        if not worked:
            from quartic import test
            worked=any(test(s,u,p,field,a,El,k) for k in (0,1,2,3));reading='full quartic extension'
            if not worked:worked=test(s,u,p,field,a,El,1,True);reading='second prolongation'
        print(st,reading,worked,flush=True)
        if not worked:unresolved.append(d)
    # Reciprocal plane chart sends the point at infinity to zero.
    flip=pow(s,-1,p)
    with contextlib.redirect_stdout(io.StringIO()):
        h,t=attachment.test(flip,u*flip%p,0,4)
    if (h+t)[-1]!=0:
        from quartic import test
        field=flint.fq_default_ctx(p,1)
        assert any(test(flip,u*flip%p,p,field,El(0),El,k,more) for k,more in ((1,False),(2,False),(1,True)))
    print('infinity verified; reference section',h+t,'unresolved',unresolved,flush=True)
    return unresolved
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    for a,b in [('s',4),('u',7),('p',101)]:cli.add_argument('--'+a,type=int,default=b)
    args=cli.parse_args();assert not cover(args.s,args.u,args.p)
