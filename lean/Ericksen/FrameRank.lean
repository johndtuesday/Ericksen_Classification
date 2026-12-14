import Ericksen.FrameScale
import Ericksen.RealRank
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Ericksen.Frame
noncomputable section
open scoped ContDiff
open Set Filter Topology Local Compatibility MvPolynomial

/-- The coordinate-ring formulation of the fixed-spectrum dimension input. -/
def DimensionBound (d : Vec 3) : Prop :=
  Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) ≤ 3

/-- The three polynomial determining columns and the weighted Euler column,
applied to the four real coefficients (u¹,u²,u³,γ). -/
def motionColumns (d : Vec 3) (s : Vec 17) (v : Vec 4) (j : Fin 17) : ℝ :=
  (∑ i : Fin 3, v i.castSucc * eval s (circuit d (geometricRhs d) i j)) +
    v 3 * weight j * s j

private def displace (b : Fin 3 → V) : Vec 4 →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) i.castSucc).smulRight (b i)

private theorem displace_apply (b : Fin 3 → V) (v : Vec 4) :
    displace b v = ∑ i, v i.castSucc • b i := by simp [displace,ContinuousLinearMap.sum_apply]

/-- At every actual point, including a singular image point, the real
17-by-4 matrix has a nonzero kernel vector under the dimension bound. -/
theorem kernel_at (d : Vec 3) (bound : DimensionBound d) {P : Set V}
    {e : Fin 3 → V → V} {x : V → Vec 9} (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) :
    ∃ v : Vec 4, v ≠ 0 ∧ motionColumns d (state17 e x y) v = 0 := by
  classical
  let S : V → Vec 17 := state17 e x
  let L := displace (fun i => e i y)
  let z := fun v : Vec 4 => y + L v
  let T : Vec 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  let g := fun v : Vec 4 => 1 + T v
  let f := fun v => dilation (g v) (S (z v))
  have z0 : z 0 = y := by simp [z]
  have g0 : g 0 = 1 := by simp [g]
  have dz : HasFDerivAt z L 0 := L.hasFDerivAt.const_add y
  have dg : HasFDerivAt g T 0 := T.hasFDerivAt.const_add 1
  have sm : ContDiffAt ℝ ∞ S (z 0) := z0 ▸ h.state_smooth hy
  have cz : ContDiffAt ℝ ∞ z 0 := contDiffAt_const.add L.contDiff.contDiffAt
  have cg : ContDiffAt ℝ ∞ g 0 := contDiffAt_const.add T.contDiff.contDiffAt
  have cf : ContDiffAt ℝ ∞ f 0 := contDiffAt_pi.mpr fun j =>
    (cg.pow (weight j)).mul (((contDiffAt_pi.mp sm j).comp 0 cz))
  let D := fderiv ℝ f 0
  have hd := cf.hasStrictFDerivAt (by simp)
  have act (v) : D v = motionColumns d (S y) v := by
    funext j
    have ds := ((contDiffAt_pi.mp sm j).differentiableAt (by simp)).hasFDerivAt.comp 0 dz
    have pw := (hasDerivAt_pow (weight j) (g 0)).comp_hasFDerivAt 0 dg
    have du := (hasFDerivAt_pi'.mp hd.hasFDerivAt j).unique (pw.mul ds)
    have eq := DFunLike.congr_fun du v
    have spatial : fderiv ℝ (fun p => S p j) y (L v) =
        ∑ i : Fin 3, v i.castSucc * eval (S y) (circuit d (geometricRhs d) i j) := by
      rw [show L v = _ from displace_apply _ _,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      exact congrArg (v i.castSucc * ·) (h.follows_circuit y hy i j)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,g0,z0,
      Function.comp_apply,one_pow,one_mul,mul_one,spatial,show T v = v 3 from rfl] at eq
    change D v j = _
    rw [eq]
    change _ = _ + v 3 * (weight j : ℝ) * S y j
    ring
  by_contra hno
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    by_contra nz
    exact hno ⟨v,nz,(act v).symm.trans hv⟩
  have localP : ∀ᶠ v in 𝓝 0, z v ∈ P := cz.continuousAt.preimage_mem_nhds (z0 ▸ h.op.mem_nhds hy)
  have lower := RealRank.dimension_of_injective_derivative (paperIdeal d) f 0 D hd inj
    (localP.mono fun v hv Q hq => scaled_compatibility h hv (g v) Q hq)
  exact (by norm_num : ¬ (4 : Cardinal) ≤ 3) (lower.trans bound)

/-- On one open neighborhood of an actual fixed-spectrum incompressible chart
the oriented smooth principal frame has pointwise real motion dependence. -/
theorem actual_kernel (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (Matrix.diagonal d))
    (bound : DimensionBound d) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose * U z = 1 ∧
      spatialB c z = BlockStress.conjugate (U z) (Matrix.diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧
      ∃ v : Vec 4, v ≠ 0 ∧
        motionColumns d (state17 (eigenFrame d U) (measured (eigenFrame d U) d) z) v = 0 := by
  obtain ⟨U,hu⟩ := oriented_eigenframe c d distinct fixed
  obtain ⟨P,base,_,h⟩ := chart_smooth_system c inc d positive distinct U (hu.mono fun _ hyp => hyp.2)
  refine ⟨U,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [hu,h.op.mem_nhds base] with y ort hy
  exact ⟨ort.1,ort.2.1,ort.2.2.1,ort.2.2.2,kernel_at d bound h hy⟩

end
end Ericksen.Frame
