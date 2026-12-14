import Ericksen.NormalizedRotationImage
import Ericksen.FrameMotion

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Compatibility

/-- Rescale a measured Killing column by the material radius. Each of the
seventeen row values scales by its own state weight, including off the kernel. -/
theorem scaled_killing_rows {d : V} {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9}
    (h : SmoothSystem P e x d) {z : V} (hz : z∈P) {r : ℝ} (nz : r≠0) (v : V) :
    motionColumns d (dilation r (state17 e x z)) (Fin.snoc (fun i => v i/r) 0) =
      dilation r (motionColumns d (state17 e x z) (Fin.snoc v 0)) := by
  funext j
  simp only [dilation,motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,
    Fin.snoc_last,zero_mul,add_zero]
  change (∑ i, v i/r * determining d i (dilation r (state17 e x z)) j) =
    r^weight j * ∑ i,v i * determining d i (state17 e x z) j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [determining_scale h hz,pow_succ]
  field_simp; ring

/-- A differentiable physical orbit fixes the measured state germ along the
orbit. Its tangent components therefore solve the actual zero-rate system
after any nonzero constant change of length at the mark. -/
theorem orbit_mark_kernel {d : V} {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9}
    (h : SmoothSystem P e x d) {z : V} (hz : z∈P) (v : V) {γ : ℝ → V}
    (mark : γ 0=z) (tangent : HasDerivAt γ (∑ i,v i • e i z) 0)
    (fixed : state17 e x ∘ γ =ᶠ[𝓝 0] fun _ => state17 e x z) {r : ℝ} (nz : r≠0) :
    motionColumns d (dilation r (state17 e x z)) (Fin.snoc (fun i => v i/r) 0)=0 := by
  have reg := (h.state_smooth hz).differentiableAt (by simp)
  have ds := (mark ▸ reg.hasFDerivAt : HasFDerivAt (state17 e x) (fderiv ℝ (state17 e x) z) (γ 0)).comp_hasDerivAt 0 tangent
  have zero : fderiv ℝ (state17 e x) z (∑ i,v i • e i z)=0 := by
    rw [←ds.deriv,fixed.deriv_eq,deriv_const]
  rw [scaled_killing_rows h hz nz]
  have raw : motionColumns d (state17 e x z) (Fin.snoc v 0)=0 := by
    rw [←variation_columns h hz (fun _ => v) 0,variation,assemble,zero,zero_smul,add_zero]
  rw [raw]
  funext j
  simp [dilation]

end
end Ericksen.Plane
