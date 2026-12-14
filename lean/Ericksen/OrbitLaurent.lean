import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Polynomial
variable {ι : Type*} [Fintype ι]

/-- The orthonormal cylindrical components have powers from −2 through 2. -/
def laurentRow (a b c d e r : ℝ) : ℝ := a/r^2 + b/r + c + d*r + e*r^2

private def row (a b c d e : ℝ) : ℝ[X] :=
  C a + C b*X + C c*X^2 + C d*X^3 + C e*X^4

private theorem square_row (a b c d e : ℝ) :
    row a b c d e ^ 2 =
    C (a^2) + C (2*a*b)*X + C (b^2+2*a*c)*X^2 + C (2*a*d+2*b*c)*X^3 +
    C (c^2+2*a*e+2*b*d)*X^4 + C (2*b*e+2*c*d)*X^5 +
    C (d^2+2*c*e)*X^6 + C (2*d*e)*X^7 + C (e^2)*X^8 := by
  simp only [row,map_add,map_mul,map_pow,map_ofNat]; ring

private theorem vanish {f : ι → ℝ} (eq : ∑ i,f i^2=0) (i : ι) : f i=0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp eq i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp h

/-- A local real sum-of-squares identity kills every nonconstant Laurent mode.
The marked level can be anywhere away from zero. -/
theorem laurent_modes_vanish (a b c d e : ι → ℝ) {o S : ℝ} (ho : o≠0)
    (fixed : ∀ᶠ r in 𝓝 o, ∑ i,(laurentRow (a i) (b i) (c i) (d i) (e i) r)^2=S) :
    ∀ i,a i=0 ∧ b i=0 ∧ d i=0 ∧ e i=0 := by
  let p := fun i => row (a i) (b i) (c i) (d i) (e i)
  have polynomial : ∑ i,p i^2 = C S*X^4 := by
    apply eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds o
    filter_upwards [fixed,isOpen_ne.mem_nhds ho] with r hr nr
    change eval r (∑ i,p i^2)=eval r (C S*X^4)
    simp only [eval_finset_sum,eval_pow,eval_mul,eval_C,eval_X]
    rw [← hr,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp [p,row,laurentRow]; field_simp [nr]; ring
  have equal (n : ℕ) := congrArg (fun p : ℝ[X] => p.coeff n) polynomial
  simp only [finset_sum_coeff,p,square_row,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at equal
  have lo : ∀ i,a i=0 := vanish (by simpa using equal 0)
  have hi : ∀ i,e i=0 := vanish (by simpa using equal 8)
  have lo' : ∀ i,b i=0 := vanish (by simpa [lo] using equal 2)
  have hi' : ∀ i,d i=0 := vanish (by simpa [hi] using equal 6)
  exact fun i => ⟨lo i,lo' i,hi' i,hi i⟩

/-- Local constancy of the squared norm of an affine real tuple forces all
slopes to vanish, including on an interval about zero. -/
theorem planar_slopes_vanish (b m : ι → ℝ) {o S : ℝ}
    (fixed : ∀ᶠ s in 𝓝 o, ∑ i,(b i + m i*s)^2=S) : ∀ i,m i=0 := by
  let p := fun i => C (b i)+C (m i)*X
  have poly : ∑ i,p i^2 = C S := by
    apply eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds o
    filter_upwards [fixed] with r hr
    simpa [p,eval_finset_sum] using hr
  have expanded (i) : p i^2 = C (b i^2)+C (2*b i*m i)*X+C (m i^2)*X^2 := by
    simp only [p,map_mul,map_ofNat,map_pow]; ring
  apply vanish
  have h := congrArg (fun q : ℝ[X] => q.coeff 2) poly
  simp only [finset_sum_coeff,expanded,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at h
  simpa using h

end
end Ericksen.OrbitPair
