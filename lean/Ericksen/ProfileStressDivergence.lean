import Ericksen.SixTestForceChannels

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Differentiate two scalar-weighted Cartesian tensors row by row. The
weight gradients and the unweighted divergence terms are kept separate. -/
theorem two_weight_divergence {T S : V → Mat} {a b : V → ℝ} {x : V}
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (dt : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (ds : ∀ i j, DifferentiableAt ℝ (fun y => S y i j) x) :
    divergence (fun y => a y • T y + b y • S y) x =
      a x • divergence T x + b x • divergence S x +
        (T x).mulVec (invariantGradient a x) + (S x).mulVec (invariantGradient b x) := by
  ext i
  have col (j : Fin 3) : pd j (fun y => (a y • T y + b y • S y) i j) x =
      a x * pd j (fun y => T y i j) x + b x * pd j (fun y => S y i j) x +
      T x i j * pd j a x + S x i j * pd j b x := by
    change pd j (fun y => a y * T y i j + b y * S y i j) x = _
    unfold pd
    rw [((da.hasFDerivAt.mul (dt i j).hasFDerivAt).add (db.hasFDerivAt.mul (ds i j).hasFDerivAt)).fderiv]
    simp; ring
  change (∑ j, pd j (fun y => (a y • T y + b y • S y) i j) x) = _
  simp only [col]
  simp [divergence, invariantGradient, pd, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- If the measured gradient is principal for both tensors, differentiating
weights depending on that invariant adds a single normal force. -/
theorem principal_weight_divergence {T S : V → Mat} {u : V → ℝ} {a b : ℝ → ℝ} {x : V}
    (du : DifferentiableAt ℝ u x) (da : DifferentiableAt ℝ a (u x)) (db : DifferentiableAt ℝ b (u x))
    (dt : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (ds : ∀ i j, DifferentiableAt ℝ (fun y => S y i j) x) {L M : ℝ}
    (t : (T x).mulVec (invariantGradient u x) = L • invariantGradient u x)
    (s : (S x).mulVec (invariantGradient u x) = M • invariantGradient u x) :
    divergence (fun y => a (u y) • T y + b (u y) • S y) x =
      a (u x) • divergence T x + b (u x) • divergence S x +
      (deriv a (u x) * L + deriv b (u x) * M) • invariantGradient u x := by
  have grad (f : ℝ → ℝ) (d : DifferentiableAt ℝ f (u x)) :
      invariantGradient (f ∘ u) x = deriv f (u x) • invariantGradient u x := by
    ext i; unfold invariantGradient pd
    rw [(d.hasDerivAt.hasFDerivAt.comp x du.hasFDerivAt).fderiv]; simp [mul_comm]
  apply (two_weight_divergence (a := a ∘ u) (b := b ∘ u) (da.comp x du) (db.comp x du) dt ds).trans
  rw [
    grad a da, grad b db, mulVec_smul, mulVec_smul, t, s, smul_smul, smul_smul, add_smul]
  simp only [Function.comp_apply]; abel

/-- All orders of smoothness of a Cartesian stress on an open germ pass
to its balancing pressure, initially assumed only differentiable. -/
theorem smooth_pressure_of_stress {T : V → Mat} {p : V → ℝ} {z : V}
    (sm : ∀ᶠ y in 𝓝 z, ∀ i j, ContDiffAt ℝ ∞ (fun x => T x i j) y)
    (bal : pressureBalances T p z) : ContDiffAt ℝ ∞ p z := by
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp (sm.and ((pressure_iff_primitive _ _ _).mp bal))
  have smooth (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (forceForm T) y :=
    ContDiffAt.sum fun i _ => (ContDiffAt.sum fun j _ => pd_smooth ((sub hy).1 i j) j).smul contDiffAt_const
  apply ContDiffOn.contDiffAt (s := U) _ (op.mem_nhds mem)
  apply (contDiffOn_infty_iff_fderiv_of_isOpen op).mpr
  exact ⟨fun _ h => (sub h).2.differentiableAt.differentiableWithinAt,
    (show ContDiffOn ℝ ∞ (forceForm T) U from fun y h => (smooth y h).contDiffWithinAt).congr
      (fun _ h => (sub h).2.fderiv)⟩

end
end Ericksen.Variable
