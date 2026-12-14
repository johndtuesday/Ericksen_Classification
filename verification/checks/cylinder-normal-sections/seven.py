"""Unordered planar labelings give ten representatives over the prime field of order seven."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from contextlib import redirect_stdout,redirect_stderr
from itertools import permutations
import traceback
from cover import cover
def job(t):
    s,u=t
    with open(f'seven_{s}_{u}.log','w',buffering=1) as f,redirect_stdout(f),redirect_stderr(f):
        try:r=cover(s,u,7)
        except Exception:
            traceback.print_exc();return (t,False)
        return (t,not r)
if __name__=='__main__':
    reps=sorted({min((s,u),(pow(s,-1,7),(u*pow(s,-1,7))%7)) for s,u in permutations(range(2,7),2)})
    success=True
    with ProcessPoolExecutor(3) as pool:
        for k,val in pool.map(job,reps):
            print(k,val,flush=True);success=success and val
    assert len(reps)==10 and success
