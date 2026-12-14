import Ericksen.NormalizedNetEvolution
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Increasing positive metric weights supply the real square roots used
in the normalized system. -/
theorem net_ratio_positive_of_order {w : V} (pos : ∀ i,0<w i) (ab : w 0<w 1) (bc : w 1<w 2) :
    0<netRatio w := div_pos (sub_pos.mpr ((inv_lt_inv₀ (pos 2) (pos 1)).mpr bc))
      (sub_pos.mpr ((inv_lt_inv₀ (pos 1) (pos 0)).mpr ab))

/-- Constant rescaling of two smooth frame fields rescales their actual
Lie bracket by the product of their two scale factors. -/
theorem net_constant_bracket {u v : V → V} {y : V} (du : DifferentiableAt ℝ u y) (dv : DifferentiableAt ℝ v y)
    (a b : ℝ) : bracket (fun t=>a • u t) (fun t=>b • v t) y=(a*b) • bracket u v y := by
  unfold bracket
  simp only [fderiv_const_smul dv,fderiv_const_smul du,ContinuousLinearMap.smul_apply,map_smul,smul_smul,smul_sub]
  rw [mul_comm b a]

/-- All three cyclic bracket equations in (F.1) from the actual
normalized fields; their entries use the very same normalized bends
as the evolution table. -/
theorem normalized_net_brackets {L : Fin 3 → V → ℝ} {y : V}
    (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) (A C : ℝ) :
    let e:=normalizedNetField L A C
    let B:=fun k=>normalizedNetBends L A C k y
    bracket (e 0) (e 1) y=B 4 • e 0 y+B 5 • e 1 y ∧
    bracket (e 1) (e 2) y=B 0 • e 1 y+B 1 • e 2 y ∧
    bracket (e 2) (e 0) y=B 3 • e 2 y+B 2 • e 0 y := by
  intro e B
  have sm (j : Fin 3) : DifferentiableAt ℝ (netFrameField L j) y:=
    ((reg j).neg.exp.differentiableAt (by decide)).smul (differentiableAt_const _)
  have pair (i j : Fin 3) : bracket (e i) (e j) y=
      ((netDirectionScales A C i)⁻¹*(netDirectionScales A C j)⁻¹) •
      (netD L j (L i) y • netFrameField L i y-netD L i (L j) y • netFrameField L j y) :=
    (net_constant_bracket (sm i) (sm j) _ _).trans (congrArg (_ • ·) (net_frame_bracket reg i j))
  refine ⟨?_,?_,?_⟩
  all_goals rw [pair]
  · change (A⁻¹*C⁻¹) • (_ • _- _ • _)= (netD L 1 (L 0) y/C) • (A⁻¹ • _)+(-netD L 0 (L 1) y/A) • (C⁻¹ • _)
    simp [div_eq_mul_inv,smul_sub,smul_smul,sub_eq_add_neg,mul_comm,mul_assoc,mul_left_comm]
  · change (C⁻¹*(1:ℝ)⁻¹) • (_ • _- _ • _)= (netD L 2 (L 1) y/1) • (C⁻¹ • _)+(-netD L 1 (L 2) y/C) • ((1:ℝ)⁻¹ • _)
    simp [div_eq_mul_inv,smul_sub,smul_smul,sub_eq_add_neg,mul_comm]
  · change ((1:ℝ)⁻¹*A⁻¹) • (_ • _- _ • _)= (netD L 0 (L 2) y/A) • ((1:ℝ)⁻¹ • _)+(-netD L 2 (L 0) y/1) • (A⁻¹ • _)
    simp [div_eq_mul_inv,smul_sub,smul_smul,sub_eq_add_neg,mul_comm]
end
end Ericksen.OneTwist
