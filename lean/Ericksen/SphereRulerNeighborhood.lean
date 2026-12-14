import Ericksen.EquatorialRuler
import Ericksen.PressureDilationGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open private Ericksen.Plane.radius_square from Ericksen.SphericalNormLaplacian

/-- A property holds near a mark within the physical unit sphere exactly when
it holds near its angular label in a nonpolar oriented ruler. -/
theorem ruler_unit_sphere_germ (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (z : ℝ×ℝ) (chart : Real.sin z.1≠0) (P : V → Prop) :
    (∀ᶠ y in 𝓝 (regularShellMark 0 U z),dot y y=1 → P y) ↔
      ∀ᶠ w in 𝓝 z,P (regularShellMark 0 U w) := by
  let S:=regularShellMark 0 U
  have unit (w) : dot (S w) (S w)=1 := by
    rw [←Ericksen.Plane.radius_square,(director_shell_radial_read id U ort w).1];norm_num
  constructor
  · intro near
    filter_upwards [((regular_shell_mark_smooth 0 U).continuous.continuousAt (x:=z)).tendsto.eventually near] with w hw
    exact hw (unit w)
  · intro near
    let v : V:=![0,z.1,z.2]
    let X:=spinShellChart 0 U 0
    have mp : map X (𝓝 v)=𝓝 (S z):=(spin_shell_neighborhood 0 U 0 v det chart).trans (congrArg nhds (spin_shell_zero 0 U 0 z))
    have xy : Continuous (fun w : V=>(w 1,w 2)) := (continuous_apply 1).prodMk (continuous_apply 2)
    change ∀ᶠ y in 𝓝 (S z),dot y y=1 → P y
    rw [←mp];change ∀ᶠ w in 𝓝 v,dot (X w) (X w)=1 → P (X w)
    filter_upwards [xy.continuousAt (x:=v) |>.tendsto.eventually near] with w hw
    intro on
    let b : ℝ×ℝ := (w 1,w 2)
    have ray : X w = Real.exp (w 0) • S b := by
      have eq:=spin_shell_position 0 U 0 (w 0) b
      simpa only [zero_mul,add_zero,zero_add,S,regularShellMark,shellPoint,one_smul] using eq
    rw [ray] at on ⊢
    change dotProduct (_ • _) (_ • _) = 1 at on
    rw [smul_dotProduct,dotProduct_smul] at on
    change Real.exp (w 0)*(Real.exp (w 0)*dot (S b) (S b))=1 at on
    rw [unit,mul_one] at on
    have scale : Real.exp (w 0)=1 := by nlinarith only [on,Real.exp_pos (w 0)]
    rwa [scale,one_smul]

end
end Ericksen.Plane.Dilation
