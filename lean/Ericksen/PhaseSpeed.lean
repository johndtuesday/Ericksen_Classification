import Ericksen.PhaseSchur

namespace Ericksen.Phase
open Ericksen.Local Ericksen.Frame Filter Topology
noncomputable section

def speedSq (g : Generator 0) (z : V) := dot (g.field z) (g.field z)

/-- In a based Euclidean zoom the first variation is Cartesian linear. The
quadratic remainder is exact and contains one further factor of the zoom. -/
theorem zoom_speed (g : Generator 0) (p x : V) (δ : ℝ) (hδ : δ ≠ 0) :
    (speedSq g (p+δ • x)-speedSq g p)/δ =
      2*dot (g.field p) (g.rotation x) + δ * dot (g.rotation x) (g.rotation x) := by
  have eq : g.field (p+δ • x) = g.field p + δ • g.rotation x := by
    simp [Generator.field]; abel
  simp only [speedSq,eq,dot,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp; ring

/-- Moving base points, spins and developed transverse displacements may vary.
Only the two indicated Cartesian vectors need to converge. -/
theorem zoom_speed_limit (g : ℕ → Generator 0) (p x : ℕ → V) (δ : ℕ → ℝ) (Y W : V)
    (nz : ∀ᶠ n in atTop, δ n ≠ 0) (small : Tendsto δ atTop (𝓝 0))
    (base : Tendsto (fun n => (g n).field (p n)) atTop (𝓝 Y))
    (spin : Tendsto (fun n => (g n).rotation (x n)) atTop (𝓝 W)) :
    Tendsto (fun n => (speedSq (g n) (p n+δ n • x n)-speedSq (g n) (p n))/δ n)
      atTop (𝓝 (2*dot Y W)) := by
  have prod {u v : ℕ → V} {s t : V} (h : Tendsto u atTop (𝓝 s)) (k : Tendsto v atTop (𝓝 t)) :
      Tendsto (fun n => dot (u n) (v n)) atTop (𝓝 (dot s t)) :=
    tendsto_finset_sum _ (fun i _ => (tendsto_pi_nhds.mp h i).mul (tendsto_pi_nhds.mp k i))
  have limit := ((prod base spin).const_mul 2).add (small.mul (prod spin spin))
  apply (tendsto_congr' (nz.mono (fun n hn => zoom_speed (g n) (p n) (x n) (δ n) hn))).mpr
  simpa using limit

/-- At a stationary point the distance along a nonconstant Cartesian straight
line has strictly positive second derivative at positive distance. -/
theorem radial_second (p w : P) (q : ℝ) (distance : 0 < q)
    (radius : q^2 = p 0^2+p 1^2) (stationary : p 0*w 0+p 1*w 1=0) (moving : w ≠ 0) :
    let f := fun t : ℝ => Real.sqrt ((p 0+t*w 0)^2+(p 1+t*w 1)^2)
    HasDerivAt f 0 0 ∧ HasDerivAt (deriv f) ((w 0^2+w 1^2)/q) 0 ∧ 0 < (w 0^2+w 1^2)/q := by
  let S := w 0^2+w 1^2
  have pos : 0<S := by
    by_contra! h
    have a : w 0=0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 0), show w 0^2+w 1^2≤0 from h]
    have b : w 1=0 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1), show w 0^2+w 1^2≤0 from h]
    apply moving; funext i; fin_cases i <;> assumption
  have eq : (fun t : ℝ => Real.sqrt ((p 0+t*w 0)^2+(p 1+t*w 1)^2)) =
      fun t => Real.sqrt (q^2+t^2*S) := by
    funext t; congr 1; unfold S; linear_combination -radius + 2*t*stationary
  dsimp only; rw [eq]
  have poly (t : ℝ) : HasDerivAt (fun t : ℝ => q^2+t^2*S) (2*t*S) t := by
    convert (((hasDerivAt_id t).pow 2).mul_const S).const_add (q^2) using 1; simp
  have rt (t : ℝ) := (poly t).sqrt (by positivity : q^2+t^2*S≠0)
  have atzero : Real.sqrt (q^2+(0:ℝ)^2*S) = q := by simp [Real.sqrt_sq distance.le]
  have first := rt 0
  refine ⟨by simpa using first,?_,div_pos pos distance⟩
  have d := funext (fun t => (rt t).deriv)
  rw [d]
  convert ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const S).div
    ((rt 0).const_mul 2) (by rw [atzero]; positivity)) using 1;
    simp [atzero,Real.sqrt_sq distance.le,S]; field_simp [distance.ne']; ring
end
end Ericksen.Phase
