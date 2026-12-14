import Ericksen.ParallelPlaneGauss
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- The flat Gauss equation in a second development, allowing different
constant lengths in the two transverse directions. -/
theorem parallel_scaled_curvature {P : V→V} {e : Fin 3→V→V} {v m : V→V} {K B : V→ℝ} {x : V} {t : ℝ}
    (pt : 0<t) (sP : ContDiffAt ℝ 2 P x) (se : ∀ i,ContDiffAt ℝ 2 (e i) x) (sv : ContDiffAt ℝ 1 v x) (sm : ContDiffAt ℝ 1 m x)
    (dK : DifferentiableAt ℝ K x) (g : ∀ᶠ z in 𝓝 x,gram (fun i=>e i z) (fun _=>1))
    (flat : ∀ᶠ z in 𝓝 x,fderiv ℝ (e 0) z=0)
    (rad : ∀ᶠ z in 𝓝 x,Tilt.dir v P z=e 1 z ∧ Tilt.dir m P z=t • e 2 z)
    (br : ∀ᶠ z in 𝓝 x,bracket v m z=K z • v z-B z • m z) :
    0= -(along v B x+(B x)^2)-(along m K x+(K x)^2)/t^2 := by
  let Y:=fun z=>t⁻¹ • m z;let a:=fun z=>t⁻¹*K z
  have sy : ContDiffAt ℝ 1 Y x:=contDiffAt_const.smul sm
  have eq:=parallel_plane_gauss (a:=a) (b:=B) sP se sv sy ((differentiableAt_const _).mul dK) g flat (by
    filter_upwards [rad] with z h
    exact ⟨h.1,by change fderiv ℝ P z (t⁻¹ • m z)=_;rw [map_smul,show fderiv ℝ P z (m z)=_ from h.2,smul_smul,inv_mul_cancel₀ pt.ne',one_smul]⟩) (by
    filter_upwards [br,sm.eventually (by decide)] with z h dm
    have d:=(dm.differentiableAt (by decide)).hasFDerivAt.const_smul t⁻¹
    change fderiv ℝ Y z (v z)-fderiv ℝ v z (t⁻¹ • m z)=_
    rw [show fderiv ℝ Y z=_ from d.fderiv,map_smul]
    change t⁻¹ • (fderiv ℝ m z (v z))-t⁻¹ • (fderiv ℝ v z (m z))=_
    rw [←smul_sub,show fderiv ℝ m z (v z)-fderiv ℝ v z (m z)=_ from h,smul_sub,smul_smul]
    rw [smul_comm (t⁻¹) (B z)])
  have jet : along Y a x=t⁻¹*(t⁻¹*along m K x):=by
    unfold along;rw [show fderiv ℝ a x=_ from (dK.hasFDerivAt.const_smul t⁻¹).fderiv]
    change t⁻¹*(fderiv ℝ K x (t⁻¹ • m x))=_
    rw [map_smul];rfl
  rw [jet] at eq;dsimp only [a] at eq
  convert eq using 1; ring

end
end Ericksen.Repeated
