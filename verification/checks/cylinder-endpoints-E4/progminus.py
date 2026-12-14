"""Evaluate on the positive progression s=a^-4 after the negative-sign reduction."""
from confluent import *
from pathlib import Path
def at(v):
    if not v:return zero
    def cv(p):
        ms=[(k-4*i,c) for (i,j,k),c in p.terms()];n=min(k for k,c in ms);d={}
        for k,c in ms:d[0,0,k-n]=d.get((0,0,k-n),0)+c
        return R(K.from_dict(d)*A**max(n,0),A**max(-n,0))
    return cv(v.n)/cv(v.d)
