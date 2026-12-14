import Ericksen.CylinderBlockIdentity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Matrix

/-- Orthonormal cylindrical Jacobian with radial, angular and axial row scales. -/
def block (a c b x u y h v k l : ℝ) : Mat :=
  !![a*x,0,a*u; c*y,c*h,c*v; b*k,0,b*l]

/-- Half of the first trace variation is computed from this squared norm. -/
def firstTrace (α β d x u y h v k l : ℝ) :=
  α*(x^2+u^2)+β*(y^2+h^2+v^2)+d*(k^2+l^2)

/-- The second elementary stretch trace is the sum of the squared two-row minors. -/
def secondTrace (α β d x u y h v k l : ℝ) :=
  α*β*((x*h)^2+(x*v-u*y)^2+(u*h)^2)+α*d*(x*l-u*k)^2+
  β*d*((h*k)^2+(y*l-v*k)^2+(h*l)^2)

/-- The cylindrical volume density before removing the three constant row scales. -/
theorem block_volume (a c b x u y h v k l : ℝ) :
    (block a c b x u y h v k l).det=a*c*b*(h*(x*l-u*k)) := by
  simp [block,det_fin_three]; ring

/-- The first scalar invariant is the trace of the actual material Gram matrix. -/
theorem block_trace (a c b x u y h v k l : ℝ) :
    let M := block a c b x u y h v k l
    (M.transpose*M).trace = firstTrace (a^2) (c^2) (b^2) x u y h v k l := by
  dsimp
  simp [block,firstTrace,trace,diag,mul_apply,Fin.sum_univ_three]; ring

/-- The minor sum equals the trace of the adjugate of the actual material Gram matrix. -/
theorem block_adjugate_trace (a c b x u y h v k l : ℝ) :
    let M := block a c b x u y h v k l
    (M.transpose*M).adjugate.trace = secondTrace (a^2) (c^2) (b^2) x u y h v k l := by
  intro M
  rw [adjugate_fin_three]
  simp [M,block,secondTrace,trace,diag,mul_apply,Fin.sum_univ_three]; ring

/-- A scalar Jacobian entry as a function of the variation parameter at the cylinder. -/
structure Entry (f : ℝ → ℝ) (value slope : ℝ) : Prop where
  at_zero : f 0 = value
  jet : HasDerivAt f slope 0

/-- First-order readings of all seven entries, including the off-diagonal derivatives.
Here Q is r times the axial phase derivative and J is r times the radial one. -/
structure BlockJet (p A F J U Q V D : ℝ) (x u y h v k l : ℝ → ℝ) : Prop where
  xx : Entry x 1 A
  xu : Entry u 0 U
  yy : Entry y p (p*F+J)
  hh : Entry h 1 F
  vv : Entry v 0 Q
  kk : Entry k 0 V
  ll : Entry l 1 D

/-- Multiplication of the angular radius by the phase derivative produces the pF term. -/
theorem angular_product_jet {h j : ℝ → ℝ} {p F J : ℝ}
    (radius : Entry h 1 F) (phase : Entry j p J) :
    Entry (fun t => h t*j t) p (p*F+J) := by
  constructor
  · simp [radius.at_zero,phase.at_zero]
  · convert radius.jet.mul phase.jet using 1
    rw [radius.at_zero,phase.at_zero]; ring

variable {p A F J U Q V D : ℝ} {x u y h v k l : ℝ → ℝ}

/-- Differentiate the normalized volume with respect to the variation parameter. -/
theorem volume_jet (j : BlockJet p A F J U Q V D x u y h v k l) :
    HasDerivAt (fun t => h t*(x t*l t-u t*k t)) (F+A+D) 0 := by
  convert j.hh.jet.mul ((j.xx.jet.mul j.ll.jet).sub (j.xu.jet.mul j.kk.jet)) using 1
  rw [j.hh.at_zero,j.xx.at_zero,j.ll.at_zero,j.xu.at_zero,j.kk.at_zero]; ring

/-- Differentiate the forward trace, retaining a free axial derivative D. -/
theorem first_trace_jet (j : BlockJet p A F J U Q V D x u y h v k l) (α β d : ℝ) :
    HasDerivAt (fun t => firstTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t))
      (2*(α*A+β*((1+p^2)*F+p*J)+d*D)) 0 := by
  convert ((((j.xx.jet.pow 2).add (j.xu.jet.pow 2)).const_mul α).add
    ((((j.yy.jet.pow 2).add (j.hh.jet.pow 2)).add (j.vv.jet.pow 2)).const_mul β)).add
    (((j.kk.jet.pow 2).add (j.ll.jet.pow 2)).const_mul d) using 1
  simp [j.xx.at_zero,j.xu.at_zero,j.yy.at_zero,j.hh.at_zero,j.vv.at_zero,j.kk.at_zero,j.ll.at_zero]; ring

/-- Differentiate the adjugate trace through the two-row minors. -/
theorem second_trace_jet (j : BlockJet p A F J U Q V D x u y h v k l) (α β d : ℝ) :
    HasDerivAt (fun t => secondTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t))
      (2*(α*β*(A+F)+α*d*(A+D)+β*d*((1+p^2)*(F+D)+p*J))) 0 := by
  have m₁ := j.xx.jet.mul j.hh.jet
  have m₂ := (j.xx.jet.mul j.vv.jet).sub (j.xu.jet.mul j.yy.jet)
  have m₃ := j.xu.jet.mul j.hh.jet
  have m₄ := (j.xx.jet.mul j.ll.jet).sub (j.xu.jet.mul j.kk.jet)
  have m₅ := j.hh.jet.mul j.kk.jet
  have m₆ := (j.yy.jet.mul j.ll.jet).sub (j.vv.jet.mul j.kk.jet)
  have m₇ := j.hh.jet.mul j.ll.jet
  convert (((((m₁.pow 2).add (m₂.pow 2)).add (m₃.pow 2)).const_mul (α*β)).add
    ((m₄.pow 2).const_mul (α*d))).add
    ((((m₅.pow 2).add (m₆.pow 2)).add (m₇.pow 2)).const_mul (β*d)) using 1
  simp [j.xx.at_zero,j.xu.at_zero,j.yy.at_zero,j.hh.at_zero,j.vv.at_zero,j.kk.at_zero,j.ll.at_zero]; ring

/-- Determinant separating the axial squared stretch from the radial-angular block. -/
def axialGap (α β d p : ℝ) := (α-d)*(β-d)-β*d*p^2

/-- The gap is exactly the characteristic determinant of the transverse block at d. -/
theorem gap_is_determinant (α β d p : ℝ) :
    (!![α+β*p^2-d,β*p;β*p,β-d] : Matrix (Fin 2) (Fin 2) ℝ).det=axialGap α β d p := by
  simp [det_fin_two,axialGap]; ring

/-- Coefficient of the inverse-square radial phase perturbation. -/
def phaseFactor (α β p : ℝ) := (β*(1+p^2)-α)/(2*β*p)

/-- Elimination of both trace variations and volume. All divisions are justified by the
mixed shear, angular scale and the transverse spectral gap. -/
theorem trace_elimination {α β d : ℝ} (gap : axialGap α β d p ≠ 0)
    (angular : β≠0) (mixed : p≠0) (vol : F+A+D=0)
    (forward : α*A+β*((1+p^2)*F+p*J)+d*D=0)
    (inverse : α*β*(A+F)+α*d*(A+D)+β*d*((1+p^2)*(F+D)+p*J)=0) :
    A = -F ∧ D=0 ∧ J = -2*phaseFactor α β p*F := by
  have h : axialGap α β d p*(A+F)=0 := by
    unfold axialGap
    linear_combination inverse - d*forward - (α*d+β*d*(1+p^2)-d^2)*vol
  have zero := (mul_eq_zero.mp h).resolve_left gap
  refine ⟨by linarith,by linarith,?_⟩
  unfold phaseFactor
  field_simp [angular,mixed]
  linear_combination 2*(forward - α*zero - d*(vol-zero))

/-- Fixed volume and both fixed stretch traces on a germ in the variation parameter
give the radial Euler equation, axial independence and the radial phase derivative. -/
theorem fixed_invariants (j : BlockJet p A F J U Q V D x u y h v k l) {α β d : ℝ}
    (gap : axialGap α β d p≠0) (angular : β≠0) (mixed : p≠0)
    (vol : ∀ᶠ t in 𝓝 (0:ℝ),h t*(x t*l t-u t*k t)=1)
    (one : ∀ᶠ t in 𝓝 (0:ℝ),firstTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)
      =α+β*(1+p^2)+d)
    (two : ∀ᶠ t in 𝓝 (0:ℝ),secondTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)
      =α*β+α*d+β*d*(1+p^2)) :
    A = -F ∧ D=0 ∧ J = -2*phaseFactor α β p*F := by
  have v₀ := (volume_jet j).unique ((hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq vol)
  have t₁ := (first_trace_jet j α β d).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq one)
  have t₂ := (second_trace_jet j α β d).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq two)
  exact trace_elimination gap angular mixed v₀ (by linarith) (by linarith)

end
end Ericksen.Plane.CylinderModes
