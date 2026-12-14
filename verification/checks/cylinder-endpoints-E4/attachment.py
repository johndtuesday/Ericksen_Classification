"""Local cylinder attachment test in two ambient linear sections.

All frame differentiations precede chart and slice restriction.  The
monomial multiples used after restriction are ordinary ideal operations.
"""
from itertools import combinations_with_replacement
from functools import lru_cache
import argparse
import flint
import sympy as sp
from circuit import Circuit,RAW,col,rhs,multiply

P=101
h,u=sp.symbols('h u')
def system(s, U):
    H=(s-1)*pow(U-1,-1,P)%P
    def coeff(v):
        z=sp.cancel(sp.sympify(v).subs({h:H,u:U}))
        return int(z.p)*pow(int(z.q),-1,P)%P
    m=Circuit(coeff)
    ring=flint.nmod_mpoly_ctx.get(['x'+str(i) for i in range(17)],P)
    z=ring.gens();zero=ring.constant(0)
    blocks=m.evaluate(RAW,z); Y,E=col(blocks['Y']),col(blocks['E'])
    B=rhs(Y,E,blocks['J'],blocks['N'],blocks['C']);T=multiply(blocks['T'],B)
    ff=[[data.get(i*size+j,zero) for data,size in ((Y,9),(E,6),(T,2)) for j in range(size)] for i in range(3)]
    def deriv(f,i):
        return sum((f.derivative(j)*ff[i][j] for j in range(17)),zero)
    low=list(col(blocks['low']).values()); debts=list(multiply(blocks['L'],B).values())
    seed=low+debts
    comm=[]
    for i,j,n in ((0,1,0),(0,2,3),(1,2,6)):
        for t in (15,16):
            comm.append(deriv(ff[j][t],i)-deriv(ff[i][t],j)-sum((z[n+k]*ff[k][t] for k in range(3)),zero))
    first=comm+[deriv(g,i) for g in seed for i in range(3)]
    return seed+first,deriv,first

def pivots(mat):
    red,rank=mat.rref()
    return [next(j for j in range(mat.ncols()) if red[i,j]) for i in range(rank)]

def graded_tail(n,relations,degree,steps=5,check_dense=False):
    """Multiply last-degree initial forms, reducing by a chosen parent first."""
    dims=[]
    for d in range(degree+1,degree+steps+1):
        def raised(m,i):return tuple(sorted(m+(i,)))
        @lru_cache(None)
        def normal(m):
            for i in sorted(set(m)):
                a=list(m);a.remove(i); parent=tuple(a)
                if parent not in relations:continue
                out={}
                for ex,c in relations[parent].items():
                    if ex==parent:continue
                    term=raised(ex,i)
                    assert term>m
                    for k,b in normal(term).items():out[k]=(out.get(k,0)-c*b)%P
                return {k:c for k,c in out.items() if c}
            return {m:1}
        mons=list(combinations_with_replacement(range(n),d))
        cand=[m for m in mons if normal(m)=={m:1}]
        # The remaining ways to reduce a monomial impose exact further relations.
        small=[]
        for parent,row in relations.items():
            for i in range(n):
                rr={}
                for ex,c in row.items():
                    for k,b in normal(raised(ex,i)).items():rr[k]=(rr.get(k,0)+c*b)%P
                if any(rr.values()):small.append(rr)
        if cand and small:
            mat=flint.nmod_mat([[r.get(m,0) for m in cand] for r in small],P)
            reduced,rank=mat.rref()
            pairs=[{m:int(reduced[i,j]) for j,m in enumerate(cand) if reduced[i,j]} for i in range(rank)]
        else:pairs=[]
        final={min(r):r for r in pairs}
        dims.append(len(cand)-len(final))
        if check_dense and d==degree+1:
            # Independent full degree-(D+1) Macaulay rank, without parent reduction.
            columns={m:j for j,m in enumerate(mons)}
            dense=flint.nmod_mat(n*len(relations),len(mons),P)
            for ri,row in enumerate(relations.values()):
                for i in range(n):
                    for ex,c in row.items():dense[n*ri+i,columns[raised(ex,i)]]=c
            assert len(mons)-dense.rank()==dims[-1]
            print('Independent full degree-five Macaulay check:',dense.nrows(),dense.ncols(),dims[-1],flush=True)
        if not dims[-1]:break
        if d==degree+steps:break
        nextrel={}
        for m in mons:
            rem=normal(m).copy()
            for pivot in set(rem)&set(final):
                c=rem.pop(pivot)
                for ex,b in final[pivot].items():
                    if ex!=pivot:rem[ex]=(rem.get(ex,0)-c*b)%P
            if rem!={m:1}:
                nextrel[m]={m:1,**{ex:(-b)%P for ex,b in rem.items() if b}}
        relations=nextrel
    return dims

def test(s,U,mix,degree,more=False,onecut=False,check_dense=False):
    ambient,deriv,extra=system(s,U)
    if more: ambient += [deriv(g,i) for g in extra for i in range(3)]
    n=17
    p=[mix,1,0,0,0,0,0,0,0,-mix,0,0,0,0,0,0,0]
    # Translate to the cylinder, then fix x1=1 and x0=mix; x0 is one slice.
    ix=[i for i in range(n) if i not in (0,1)]
    R=flint.nmod_mpoly_ctx.get(['z'+str(i) for i in ix],P)
    z=R.gens(); zero=R.constant(0)
    subs=[R.constant(v%P) for v in p]
    for i,var in zip(ix,z): subs[i]+=var
    pol=[g.compose(*subs,ctx=R) for g in ambient if g]
    if not onecut:
        pol.append(sum(((3*i*i+5*i+7)*v for i,v in zip(ix,z)),zero))
    pol=[g for g in pol if g]
    m=len(ix); unit=lambda i:tuple(int(i==j) for j in range(m))
    rows=[{tuple(e):int(c) for e,c in g.to_dict().items() if sum(e)<=degree} for g in pol]
    assert all((0,)*m not in r for r in rows)
    L=flint.nmod_mat([[r.get(unit(j),0) for j in range(m)] for r in rows],P)
    selected=pivots(L); indices=pivots(L.transpose()); free=[j for j in range(m) if j not in selected]
    A=flint.nmod_mat([[L[i,j] for j in selected] for i in indices],P)
    inv=A.inv(); tiny=flint.nmod_mpoly_ctx.get(['v'+str(j) for j in free],P); T=tiny.gens();O=tiny.constant(0)
    V=[O for _ in ix]
    for i,v in zip(free,T):V[i]=v
    # Homogeneous substitution evaluated by degree avoids large intermediate powers.
    def subblocks(slots, deg):
        mono=[{} for _ in range(m)]
        for i,value in enumerate(slots):
            split=[{} for _ in range(deg+1)]
            for ex,c in value.to_dict().items():
                if sum(ex)<=deg: split[sum(ex)][ex]=c
            mono[i]=[tiny.from_dict(q) for q in split]
        @lru_cache(None)
        def mon(ex,k):
            if not ex:return tiny.constant(int(k==0))
            if len(ex)>k:return O
            return sum((mono[ex[0]][a]*mon(ex[1:],k-a) for a in range(1,k-len(ex)+2)),O)
        return mon
    rs=[[(tuple(i for i,v in enumerate(e) for _ in range(v)),c) for e,c in r.items()] for r in rows]
    def order(row,mon,k):
        return sum((c*mon(e,k) for e,c in row if len(e)<=k),O)
    for k in range(1,degree+1):
        mon=subblocks(V,k); resid=[order(rs[i],mon,k) for i in indices]
        for t,j in enumerate(selected):V[j]-=sum((int(inv[t,b])*v for b,v in enumerate(resid)),O)
    mon=subblocks(V,degree)
    allrows=[[order(row,mon,k) for k in range(2,degree+1)] for row in rs]
    for i in indices: assert not any(allrows[i])
    # Truncated Macaulay row echelon. Lowest total degree first. A missing
    # degree-D quotient is a Nakayama certificate in the actual local ring.
    nv=len(free); mons=[e for d in range(2,degree+1) for e in combinations_with_replacement(range(nv),d)]
    basis={e:i for i,e in enumerate(mons)}; columns=len(basis)
    def exps(e):return tuple(i for i,k in enumerate(e) for _ in range(k))
    rrseq=[]
    for rr0 in allrows:
        v={basis[exps(e)]:int(c) for g in rr0 for e,c in g.to_dict().items()}
        if v:rrseq.append(v)
    def echelon(vectors):
        mat=flint.nmod_mat(len(vectors),columns,P)
        for i,row in enumerate(vectors):
            for j,value in row.items():mat[i,j]=value
        return mat.rref()
    # Keep the complete jets during row operations. Cancelling a quadratic
    # can produce a cubic with a nonzero leading coefficient.
    reduced,rank=echelon(rrseq)
    for iteration in range(degree-2):
        independent=[{j:int(reduced[i,j]) for j in range(columns) if reduced[i,j]} for i in range(rank)]
        multiplied=[]
        for v in independent:
            for x in range(nv):
                row={basis[tuple(sorted(mons[j]+(x,)))]:c for j,c in v.items() if len(mons[j])<degree}
                if row:multiplied.append(row)
        nr,newrank=echelon(independent+multiplied)
        reduced=nr
        if newrank==rank:break
        rank=newrank
    heads={next(j for j in range(columns) if reduced[i,j]) for i in range(rank)}
    lengths=[1,nv]+[sum(j not in heads and len(e)==d for j,e in enumerate(mons)) for d in range(2,degree+1)]
    print(f'd=({s},1,{U}) a={mix} mod {P}; {len(ambient)} ambient equations; {len(selected)} linear pivots; local Hilbert counts {lengths}',flush=True)
    dims=[]
    if lengths[-1]:
        homogeneous={}
        for i in range(rank):
            j=next(j for j in range(columns) if reduced[i,j])
            if len(mons[j])==degree:
                homogeneous[mons[j]]={mons[k]:int(reduced[i,k]) for k in range(j,columns) if reduced[i,k]}
        dims=graded_tail(nv,homogeneous,degree,check_dense=check_dense)
        print('higher-degree bounds from these initial forms:',dims,flush=True)
    return lengths,dims
if __name__=='__main__':
 cli=argparse.ArgumentParser()
 for key,v in [('s',2),('u',5),('a',1),('degree',3)]:cli.add_argument('--'+key,type=int,default=v)
 cli.add_argument('--more',action='store_true');cli.add_argument('--onecut',action='store_true')
 cli.add_argument('--check-dense',action='store_true')
 a=cli.parse_args();test(a.s,a.u,a.a,a.degree,a.more,a.onecut,a.check_dense)
