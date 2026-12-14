import Ericksen.PairedLeafElimination

namespace Ericksen.Variable
open Set Filter Topology
noncomputable section

/-- B.14 on an entire measured level rectangle. Both G and the twist
agree at any two points of the rectangle, including on a level where Q=0. -/
theorem paired_leaf_constant {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0)
    {g a b h : ℝ→ℝ→ℝ} (eqs : pairedLeafEquations U T u q g a b h)
    {s v t w : ℝ} (hs : s∈U) (hv : v∈U) (ht : t∈T) (hw : w∈T) :
    g s t=g v w ∧ a s t=a v w := by
  have aff:=fun {x y} (hx : x∈U) (hy : y∈T)=>paired_leaf_affine_obstruction ou cu ot ct pu one eqs hx hy
  have along (x z y : ℝ) (hx : x∈U) (hz : z∈U) (hy : y∈T) : g x y=g z y ∧ a x y=a z y:=by
    constructor
    · exact constant_on_interval ou cu (fun k hk=>((eqs k hk y hy).2.1 g (by simp)).hasDerivAt.congr_deriv (aff hk hy).1) hx hz
    · exact constant_on_interval ou cu (fun k hk=>((eqs k hk y hy).2.1 a (by simp)).hasDerivAt.congr_deriv (eqs k hk y hy).2.2.2.1) hx hz
  refine ⟨(along s v t hs hv ht).1.trans (constant_on_interval ot ct ?_ ht hw),
    (along s v t hs hv ht).2.trans (constant_on_interval ot ct (fun y hy=>((eqs v hv y hy).2.2.1 a (by simp)).hasDerivAt.congr_deriv (aff hv hy).2) ht hw)⟩
  intro y hy
  obtain ⟨pg,dx,dy,_,c₁,_,c₃,_,_,g₂⟩:=eqs v hv y hy
  apply (dy g (by simp)).hasDerivAt.congr_deriv
  change leafEta g v y=0
  dsimp only at c₁ c₃ g₂
  rw [(aff hv hy).1] at c₁ c₃
  by_cases zero : (u^3-1)*q-u^2=0
  · have pq : (u^3-1)*q=u^2:=by linarith
    have nq : q≠0:=fun e=>by rw [e,mul_zero] at pq;nlinarith
    have coeff : u^2*q-u≠0:=by
      intro e
      exact pu.ne' (by linear_combination (u^3-1)*e-u^2*pq)
    have az : a v y≠0:=by
      intro e;rw [zero,e] at g₂
      have zz : (u^2*q-u)*g v y^2=0:=by linarith
      exact (mul_ne_zero coeff (pow_ne_zero 2 pg.ne')) zz
    have freeze (k : ℝ) (hk : k∈U) : b k y=b v y:=by
      obtain ⟨gg,aa⟩:=along k v y hk hv hy
      obtain ⟨_,_,_,_,_,_,_,_,_,e⟩:=eqs k hk y hy
      try dsimp only at e
      rw [gg,aa,zero] at e;rw [zero] at g₂
      apply mul_left_cancel₀ (mul_ne_zero one az)
      linear_combination g₂-e
    have loc : (fun k=>b k y) =ᶠ[𝓝 v] fun _=>b v y:=Filter.mem_of_superset (ou.mem_nhds hv) freeze
    have bx : leafXi b v y=0:=by simp [leafXi,loc.deriv_eq]
    rw [bx] at c₃
    exact (mul_eq_zero.mp (show q*leafEta g v y=0 by linarith)).resolve_left nq
  · exact (mul_eq_zero.mp (show ((u^3-1)*q-u^2)*leafEta g v y=0 by linarith)).resolve_left zero

/-- In B.15 the measured shape matrix is constant on the entire level,
has determinant zero, and has a nonzero diagonal entry. This includes
q=0, where the other diagonal entry is forced strictly negative. -/
theorem paired_leaf_shape {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0)
    {g a b h : ℝ→ℝ→ℝ} (eqs : pairedLeafEquations U T u q g a b h)
    {s t : ℝ} (hs : s∈U) (ht : t∈T) :
    q*g s t*h s t=b s t^2 ∧ (q*g s t≠0 ∨ h s t<0) ∧
    ∀ v∈U,∀ w∈T,b v w=b s t ∧ h v w=h s t := by
  have frozen:=fun {v w x y} (hv : v∈U) (hw : w∈T) (hx : x∈U) (hy : y∈T)=>
    paired_leaf_constant ou cu ot ct pu one eqs hv hx hw hy
  have lx:=fun {v w} (hv : v∈U) (hw : w∈T)=>(paired_leaf_affine_obstruction ou cu ot ct pu one eqs hv hw).1
  have law (v w : ℝ) (hv : v∈U) (hw : w∈T) : q*g v w*h v w=b v w^2 ∧ leafXi b v w=0 ∧ g v w*leafXi h v w=leafEta b v w:=by
    have xx : (fun k=>leafXi g k w) =ᶠ[𝓝 v] fun _=>0:=Filter.mem_of_superset (ou.mem_nhds hv) fun k hk=>lx hk hw
    have yy : g v =ᶠ[𝓝 w] fun _=>g v w:=Filter.mem_of_superset (ot.mem_nhds hw) fun k hk=>(frozen hv hk hv hw).1
    obtain ⟨p,_,_,_,_,_,c,d,e,_⟩:=eqs v hv w hw
    dsimp only at e c d
    have y0 : leafEta g v w=0:=by simp [leafEta,yy.deriv_eq]
    have xx0 : leafXi (leafXi g) v w=0:=by exact xx.deriv_eq.trans (deriv_const ..)
    rw [xx0,neg_zero] at e;rw [lx hv hw,y0] at c;rw [lx hv hw] at d
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne'),
      (mul_eq_zero.mp (show g v w*leafXi b v w=0 by linarith)).resolve_left p.ne',by linarith⟩
  refine ⟨(law s t hs ht).1,?_,?_⟩
  · by_cases nz : q=0
    · right;obtain ⟨pg,_,_,_,_,_,_,_,_,e⟩:=eqs s hs t ht
      have bz : b s t=0:=by have z:=(law s t hs ht).1;rw [nz] at z;nlinarith [sq_nonneg (b s t)]
      rw [nz,bz] at e
      apply lt_of_not_ge;intro pos
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) pg.le) pos,mul_pos pu (sq_pos_of_pos pg),sq_nonneg ((u^3-1)*a s t)]
    · exact Or.inl (mul_ne_zero nz (eqs s hs t ht).1.ne')
  · intro v hv w hw
    have gx:=(frozen hv hw hs ht).1
    by_cases zero : q=0
    · have bz (i j : ℝ) (hi : i∈U) (hj : j∈T) : b i j=0:=by
        have z:=(law i j hi hj).1;rw [zero] at z;nlinarith [sq_nonneg (b i j)]
      refine ⟨(bz v w hv hw).trans (bz s t hs ht).symm,?_⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,e⟩:=eqs v hv w hw
      obtain ⟨_,_,_,_,_,_,_,_,_,f⟩:=eqs s hs t ht
      rw [zero,gx,(frozen hv hw hs ht).2,bz v w hv hw] at e
      rw [zero,bz s t hs ht] at f
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 pu.ne')) (eqs s hs t ht).1.ne')
      linear_combination e-f
    · have bx {i k j : ℝ} (hi : i∈U) (hk : k∈U) (hj : j∈T) : b i j=b k j:=
        constant_on_interval ou cu (fun z hz=>((eqs z hz j hj).2.1 b (by simp)).hasDerivAt.congr_deriv (law z j hz hj).2.1) hi hk
      have by0 (j : ℝ) (hj : j∈T) : leafEta b s j=0:=by
        have hh : (fun k=>h k j) =ᶠ[𝓝 s] fun _=>h s j:=by
          filter_upwards [ou.mem_nhds hs] with k hk
          have e:=(law k j hk hj).1;rw [(frozen hk hj hs hj).1,bx hk hs hj] at e
          exact mul_left_cancel₀ (mul_ne_zero zero (eqs s hs j hj).1.ne') (e.trans (law s j hs hj).1.symm)
        have d : leafXi h s j=0:=by simp [leafXi,hh.deriv_eq]
        rw [←(law s j hs hj).2.2,d,mul_zero]
      have bb:=(bx hv hs hw).trans (constant_on_interval ot ct (fun j hj=>((eqs s hs j hj).2.2.1 b (by simp)).hasDerivAt.congr_deriv (by0 j hj)) hw ht)
      refine ⟨bb,?_⟩
      have e:=(law v w hv hw).1;rw [gx,bb] at e
      exact mul_left_cancel₀ (mul_ne_zero zero (eqs s hs t ht).1.ne') (e.trans (law s t hs ht).1.symm)

end
end Ericksen.Variable
