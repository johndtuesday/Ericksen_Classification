import Ericksen.VariablePolynomialReturn

namespace Ericksen.Variable
open Set Filter Topology Polynomial
noncomputable section

/-- Derivative along the first adapted coordinate on one fixed invariant leaf. -/
def leafXi (f : ℝ→ℝ→ℝ) (s t : ℝ) := deriv (fun v=>f v t) s

/-- Derivative along the second adapted coordinate on one fixed invariant leaf. -/
def leafEta (f : ℝ→ℝ→ℝ) (s t : ℝ) := deriv (f s) t

/-- Pointwise hypotheses of the B.13–B.15 elimination on a coordinate rectangle.
The two Gauss and the two current Codazzi equations are stated before division
by q or Q. The constants u and q refer to this one invariant level. -/
def pairedLeafEquations (U T : Set ℝ) (u q : ℝ) (g a b h : ℝ→ℝ→ℝ) : Prop :=
  ∀ s∈U,∀ t∈T,
    let X:=fun f=>leafXi f s t;let Y:=fun f=>leafEta f s t
    let G:=g s t;let α:=a s t;let τ:=b s t;let ℓ:=h s t;let P:=u^3-1;let Q:=P*q-u^2
    0<G ∧ (∀ f∈[g,a,b,h,leafXi g],DifferentiableAt ℝ (fun v=>f v t) s) ∧
    (∀ f∈[g,a,b],DifferentiableAt ℝ (f s) t) ∧ X a=0 ∧
    Q*Y g=P*α*X g ∧ G*X g=u*P/4*Y a ∧
    G*X b+2*X g*τ=q*Y g ∧ G*X h=Y b+X g*(q*G-ℓ) ∧
    (q*G*ℓ-τ^2)*G= -X (leafXi g) ∧
    Q*G*ℓ+(u^2*q-u)/2*G^2-P*α*τ-P^2/4*α^2=0

/-- A zero derivative along a connected open coordinate interval freezes
the reading, including at a zero of the reading itself. -/
theorem constant_on_interval {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {f : ℝ→ℝ} (h : ∀ s∈I,HasDerivAt f 0 s) {s v : ℝ} (hs : s∈I) (hv : v∈I) : f s=f v :=
  op.is_const_of_deriv_eq_zero conn (fun y hy=>(h y hy).differentiableAt.differentiableWithinAt)
    (fun y hy=>(h y hy).deriv) hs hv

/-- The B.13 cleared Gauss identity forces a zero affine slope. The polynomial
is evaluated at zero only after its identity is proved from a regular germ. -/
theorem gauss_pole_obstruction {x L Q q P α D c d : ℝ} {z τ h : ℝ→ℝ}
    (nz : Q≠0) (reg : HasDerivAt z L x)
    (laws : ∀ᶠ y in 𝓝 x, 0<z y ∧ z y*τ y=c*z y+d ∧
      q*h y*(z y)^2=(z y*τ y)^2+L^2/4 ∧ Q*h y+D*z y-P*α*τ y-P^2/4*α^2=0) : L=0 := by
  by_contra live
  let N : ℝ[X]:=C c*X+C d
  let K : ℝ[X]:=C Q*(N^2+C (L^2/4))+C (q*D)*X^3-C (q*P*α)*N*X-C (q*P^2/4*α^2)*X^2
  have zero:=polynomial_of_regular_reading (w:=1) reg.continuousAt (by simpa [←deriv_fderiv,reg.deriv] using live) K (by
    filter_upwards [laws] with y ⟨_,v,g,k⟩
    simp only [K,N,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    rw [←v];linear_combination q*z y^2*k-Q*g)
  have ev:=congrArg (Polynomial.eval (0:ℝ)) zero
  simp [K,N,nz] at ev
  nlinarith [sq_pos_of_ne_zero live,sq_nonneg d]

/-- The squared gradient and the twist are stationary along the directions
asserted in B.13, including points with zero twist, zero q, or zero Q. -/
theorem paired_leaf_affine_obstruction {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U)
    (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0)
    {g a b h : ℝ→ℝ→ℝ} (eqs : pairedLeafEquations U T u q g a b h)
    {s t : ℝ} (hs : s∈U) (ht : t∈T) : leafXi g s t=0 ∧ leafEta a s t=0 := by
  let P:=u^3-1;let Q:=P*q-u^2
  have aeq (v : ℝ) (hv : v∈U) (y : ℝ) (hy : y∈T) : a v y=a s y:=by
    apply constant_on_interval ou cu _ hv hs
    intro k hk
    obtain ⟨_,dx,_,ax,_⟩:=eqs k hk y hy
    exact (dx a (by simp)).hasDerivAt.congr_deriv ax
  have ay (v : ℝ) (hv : v∈U) : leafEta a v t=leafEta a s t:=
    (show a v =ᶠ[𝓝 t] a s from Filter.mem_of_superset (ot.mem_nhds ht) (aeq v hv)).deriv_eq
  let L:=u*P/2*leafEta a s t
  have slope (v : ℝ) (hv : v∈U) : 2*g v t*leafXi g v t=L:=by
    obtain ⟨_,_,_,_,_,co,_⟩:=eqs v hv t ht
    dsimp only at co
    rw [ay v hv] at co
    dsimp [L,P];linear_combination 2*co
  have Lzero : L=0:=by
    by_cases bad : Q=0
    · have prod (y : ℝ) (hy : y∈T) : a s y*leafEta a s y=0:=by
        obtain ⟨pg,_,_,_,c₁,c₂,_⟩:=eqs s hs y hy
        dsimp only at c₂
        change Q*leafEta g s y=P*a s y*leafXi g s y at c₁
        rw [bad,zero_mul] at c₁
        rcases mul_eq_zero.mp (show P*a s y*leafXi g s y=0 from by linarith [c₁]) with h₁|h₁
        · rcases mul_eq_zero.mp h₁ with e|e
          · exact (one e).elim
          · simp [e]
        · rw [h₁,mul_zero] at c₂
          have hp : u*(u^3-1)/4≠0:=div_ne_zero (mul_ne_zero pu.ne' one) (by norm_num)
          have e:=(mul_eq_zero.mp c₂.symm).resolve_left hp
          simp [e]
      by_cases az : a s t=0
      · have all (y : ℝ) (hy : y∈T) : a s y=0:=by
          have zz: (a s y)^2=(a s t)^2:=by
            apply constant_on_interval (f:=fun v=>a s v^2) ot ct _ hy ht
            intro v hv
            have d:=((eqs s hs v hv).2.2.1 a (by simp)).hasDerivAt.pow 2
            convert d using 1 <;> dsimp [leafEta] at * <;> nlinarith [prod v hv]
          simpa [az] using zz
        have loc : a s =ᶠ[𝓝 t] fun _=>0:=Filter.mem_of_superset (ot.mem_nhds ht) all
        simp [L,leafEta,loc.deriv_eq]
      · simp [L,(mul_eq_zero.mp (prod t ht)).resolve_left az]
    · let z:=fun v=>g v t^2
      let c:=q*P*a s t/(2*Q)
      have zd (v : ℝ) (hv : v∈U) : HasDerivAt z L v:=by
        convert ((eqs v hv t ht).2.1 g (by simp)).hasDerivAt.pow 2 using 1
        simpa [leafXi] using (slope v hv).symm
      have vd (v : ℝ) (hv : v∈U) : HasDerivAt (fun k=>z k*b k t-c*z k) 0 v:=by
        obtain ⟨pg,dx,_,_,c₁,_,c₃,_⟩:=eqs v hv t ht
        change Q*_=P*a v t*_ at c₁
        rw [aeq v hv t ht] at c₁
        convert (((zd v hv).mul (dx b (by simp)).hasDerivAt).sub ((zd v hv).const_mul c)) using 1
        rw [←slope v hv]
        change 0=2*g v t*leafXi g v t*b v t+g v t^2*leafXi b v t-c*(2*g v t*leafXi g v t)
        dsimp [c];field_simp [bad];linear_combination -2*Q*g v t*c₃-2*q*g v t*c₁
      apply gauss_pole_obstruction (Q:=Q) (q:=q) (P:=P) (α:=a s t) (D:=(u^2*q-u)/2)
        (c:=c) (d:=z s*b s t-c*z s) (τ:=fun v=>b v t) (h:=fun v=>g v t*h v t) bad (zd s hs)
      filter_upwards [ou.mem_nhds hs] with v hv
      obtain ⟨pg,dx,_,_,_,_,_,_,g₁,g₂⟩:=eqs v hv t ht
      have sd : HasDerivAt (fun k=>2*g k t*leafXi g k t) 0 v:=
        (hasDerivAt_const v L).congr_of_eventuallyEq (Filter.mem_of_superset (ou.mem_nhds hv) slope)
      have sd' := (((dx g (by simp)).hasDerivAt.const_mul 2).mul (dx (leafXi g) (by simp)).hasDerivAt)
      have jet : 2*leafXi g v t*leafXi g v t+2*g v t*leafXi (leafXi g) v t=0:=sd'.unique sd
      refine ⟨sq_pos_of_pos pg,?_,?_,?_⟩
      · linarith [constant_on_interval ou cu vd hv hs]
      · dsimp [z];rw [←slope v hv];linear_combination g v t^3*g₁-g v t^2/2*jet
      · dsimp [z,Q,P];rw [←aeq v hv t ht];linear_combination g₂
  have pg:=(eqs s hs t ht).1
  have aa : leafEta a s t=0:=(mul_eq_zero.mp Lzero).resolve_left (div_ne_zero (mul_ne_zero pu.ne' one) (by norm_num))
  exact ⟨(mul_eq_zero.mp ((slope s hs).trans Lzero)).resolve_left (by positivity),aa⟩

end
end Ericksen.Variable
