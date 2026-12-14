"""Regenerate every row of the local theorem and the direct Koszul identities."""
from itertools import permutations
from attachment import test
from geometry import check
P=101
if __name__=='__main__':
    check()
    for d0,d1,d2 in permutations((4,1,7)):
        inv=pow(d1,-1,P)
        actual=test(d0*inv%P,d2*inv%P,0,4,True,True)
        assert actual==([1,9,16,18,10],[4,1,0])
    for s,u,a in ((4,7,10),(4,7,5),(4,7,1),(2,5,1)):
        actual=test(s,u,a,4,True,True,check_dense=(a==10))
        expected=([1,8,18,20,11],[6,2,0]) if a in (5,10) else ([1,8,17,18,9],[4,1,0])
        assert actual==expected
        short=test(s,u,a,4)
        assert short[0][-1]==0
    short=test(4,7,0,4)
    assert short==([1,9,15,5,0],[])
    print('All geometry, ten single-cut certificates and five two-cut controls passed.')
