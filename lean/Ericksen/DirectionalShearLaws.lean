import Ericksen.MixedLapseNonvanishing
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A weight measured from its logarithmic ruler length and the cross
derivative of its shift; the index is the differentiating direction. -/
def crossWeight (a S : V → ℝ) (j : Fin 3) (y : V) := Real.exp (a y)^4*pd j S y

/-- The paired Gauss identity, the drift comparison, and both Codazzi
separations with either ordering of the two leaf axes. -/
def directionalShearLaws (i j : Fin 3) (a b S T : V → ℝ) (d₁ d₂ d₃ : ℝ) (z : V) : Prop :=
  let A:=Real.exp (a z)
  let B:=Real.exp (b z)
  let F:=crossWeight a S j
  let G:=crossWeight b T i
  let drift:=fun g=>pd 0 g z-S z*pd i g z-T z*pd j g z
  pd j F z=0 ∧ pd i G z=0 ∧
  (d₃-d₂)*A^2*drift G+(d₃-d₁)*B^2*drift F=0 ∧
  (d₃/d₁-1)*(-(pd i (pd i b) z+(pd i b z-pd i a z)*pd i b z)/A^2)+
    (d₃/d₂-1)*(-(pd j (pd j a) z+(pd j a z-pd j b z)*pd j a z)/B^2)=
      -(d₁-d₂)/4*(F z*pd j S z/d₂-G z*pd i T z/d₁)

/-- The angular drift and Gauss identities have the same form after
both leaf directions, lengths, shifts, and ruler labels are exchanged. -/
theorem exchange_directional_laws {i j : Fin 3} {a b S T : V → ℝ} {d₁ d₂ d₃ : ℝ} {z : V}
    (h : directionalShearLaws i j a b S T d₁ d₂ d₃ z) : directionalShearLaws j i b a T S d₂ d₁ d₃ z := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · linear_combination h.2.2.1
  · linear_combination h.2.2.2

/-- The actual physical Gauss, Codazzi and mixed evolution equations
supply the ordered-axis identities. The Hessian cancels in the
comparison of transports. -/
theorem measured_directional_laws {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {z : V}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (ne : d₁≠d₂)
    (ga : pairedGaussCodazziAt u v P Q d₁ d₂ d₃ z) (ev : pairedEvolutionAt u v P Q d₁ d₂ d₃ z) :
    directionalShearLaws 1 2 (fun x=> -u x-v x) v P Q d₁ d₂ d₃ z := by
  let a:=fun y=> -u y-v y
  let A:=Real.exp (a z)
  let B:=Real.exp (v z)
  have sa : ContDiffAt ℝ 2 a z:=su.neg.sub sv
  have az : A≠0:=Real.exp_ne_zero _
  have bz : B≠0:=Real.exp_ne_zero _
  have ex (t : ℝ) : Real.exp (2*t)=Real.exp t^2:=by rw [two_mul,Real.exp_add,pow_two]
  have gx:=leaf_intrinsic_log_rate sa sv 1
  have gy:=leaf_intrinsic_log_rate sv sa 2
  have row:=ga.2.2
  dsimp only at gx gy
  rw [gx,mul_comm (Real.exp (a z)) (Real.exp (v z)),gy,ex (a z),ex (v z)] at row
  refine ⟨ga.1,ga.2.1,?_,row⟩
  have fr:=ev.2.1;have gr:=ev.2.2.1
  let f:=crossWeight a P 2
  let g:=crossWeight v Q 1
  let H:=pairLapseHessian u v 1 1 z 0 1
  change (d₁-d₂)*leafDrift P Q f z=2*(d₃-d₂)*(A/B)*H at fr
  change (d₁-d₂)*leafDrift P Q g z= -2*(d₃-d₁)*(B/A)*H at gr
  change (d₃-d₂)*A^2*leafDrift P Q g z+(d₃-d₁)*B^2*leafDrift P Q f z=0
  linear_combination (norm := (field_simp [az,bz,sub_ne_zero.mpr ne];ring))
    (d₃-d₂)*A^2/(d₁-d₂)*gr+(d₃-d₁)*B^2/(d₁-d₂)*fr
end
end Ericksen.OneTwist
