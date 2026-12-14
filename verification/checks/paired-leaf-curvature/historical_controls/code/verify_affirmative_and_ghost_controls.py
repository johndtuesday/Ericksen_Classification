#!/usr/bin/env python3
"""Exact original-source controls adapted explicitly from Formal 67.3's replay.
Affirmative local force-invariant F0/F5 checks; rank3 negative force contact.
This is not a full new Euclidean reconstruction or a replay of 47.2 interval certificates.
"""
from pathlib import Path
import sys
import sympy as s
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'source_equations'))
import geometry_core as g,bend_coordinates as b
# F0: affine source chart, exact force vanishing and first material derivatives.
zero={**dict(zip(g.r,[4,1,s.Rational(1,4)])),**dict(zip(g.V,[2,3,4])),**dict(zip(b.B,[0]*6))}
assert all(s.cancel(f.subs(zero))==0 for f in b.E)
assert all(s.cancel(b.eb(i,f).subs(zero))==0 for i in range(3) for f in b.E)
print('PASS F0 exact original force plus first material jets; inherited genuine affine control',flush=True)
# F5: signed W=-1 reciprocal work subfamily, invariant under all source directions.
U,W,V=g.V;t=s.symbols('t');
fam={b.B[0]:0,b.B[2]:0,b.B[3]:0,b.B[5]:0,b.B[1]:t,b.B[4]:(-1-U*t)/V}
gauge=dict(zip(g.r,[1,s.symbols('lam'),0]))
for f in b.E:
 assert s.cancel(f.subs(gauge).subs(fam))==0
 for i in range(3):assert s.cancel(b.eb(i,f).subs(gauge).subs(fam))==0
for i in range(3):assert s.cancel(b.eb(i,1+U*b.B[1]+V*b.B[4]).subs(gauge).subs(fam))==0
print('PASS F5 signed local reciprocal-bend invariant force and first jets; source-gauge test, inherited actual nonaffine cylinder',flush=True)
# Original 62.1 rank-three force-only ghost, explicit first original jet obstruction.
DB=s.Matrix([[b.DB[i,j,k] for j,k in b.bij] for i in range(3)])
contact={**dict(zip(g.r,[4,1,s.Rational(1,4)])),**dict(zip(g.V,[1]*3)),**dict(zip(b.B,[-s.Rational(2,3),0,s.Rational(4,15),0,s.Rational(1,5),-s.Rational(2,5)]))}
assert DB.subs(contact).rank()==3
assert all(s.cancel(f.subs(contact))==0 for f in b.E)
assert s.cancel(b.eb(2,b.E[1]).subs(contact))==-s.Rational(12,25)
print('PASS original 62.1 physical rank-three force-zero ghost has first material jet -12/25',flush=True)
print('NOTE original 47.2 rank-three first-jet ghosts and 62.3 rank-two ghost are inherited, NOT independently replayed here',flush=True)
