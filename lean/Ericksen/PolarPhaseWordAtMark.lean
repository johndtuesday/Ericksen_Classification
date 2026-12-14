import Ericksen.PolarCartesianPhaseWords
import Ericksen.StationarySections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff
open private Ericksen.Plane.planar_smooth from Ericksen.TangentSections

/-- At positive radius, finite regularity of a normalized log-coordinate
germ gives the same differentiability order in the physical Cartesian plane. -/
theorem pole_unzoom_regular {r : ℝ} (pr : 0 < r) (x : P) (f : P → ℝ) (j : ℕ)
    (reg : ContDiffAt ℝ j (fun y => r⁻¹*f (r • planar 1 0 y)) x) :
    ContDiffAt ℝ j f (r • planar 1 0 x) := by
  let T := planar 1 0
  obtain ⟨L,hL⟩ := planar_derivative_equiv (by norm_num : (1:ℝ)≠0) 0 x
  have st : ContDiffAt ℝ ∞ T x := (Ericksen.Plane.planar_smooth 1 0).contDiffAt
  have dt : HasFDerivAt T (L : P →L[ℝ] P) x := hL ▸ (st.differentiableAt (by simp)).hasFDerivAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  let inv := st.localInverse dt hn
  have atx : inv (T x)=x := st.localInverse_apply_image dt hn
  have right : ∀ᶠ z in 𝓝 (T x), T (inv z)=z := (st.hasStrictFDerivAt' dt hn).eventually_right_inverse
  let w := r • T x
  have undo : r⁻¹ • w=T x := by simp [w,smul_smul,pr.ne']
  have sm : ContDiffAt ℝ j (fun z : P => r⁻¹ • z) w := contDiffAt_const.smul contDiffAt_id
  have si : ContDiffAt ℝ j (fun z : P => inv (r⁻¹ • z)) w :=
    ((undo.symm ▸ (st.to_localInverse dt hn).of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ j inv (r⁻¹ • w))).comp w sm
  have main := (show ContDiffAt ℝ j (fun y => r⁻¹*f (r • T y)) (inv (r⁻¹ • w)) by rwa [undo,atx]).comp w si
  apply (contDiffAt_const.mul main : ContDiffAt ℝ j (fun z => r*((r⁻¹*f (r • T (inv (r⁻¹ • z)))))) w).congr_of_eventuallyEq
  have ct : Tendsto (fun z : P => r⁻¹ • z) (𝓝 w) (𝓝 (T x)) := undo ▸ sm.continuousAt.tendsto
  filter_upwards [ct.eventually right] with z hz
  simp [hz,smul_smul,pr.ne',←mul_assoc]

/-- A scalar physical horizontal phase component in the actual chart
based at the specified lifted unit-shell mark. -/
def poleShellHorizontalComponent {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (z : shellStrip) (v : Fin 2) (y : P) : ℝ :=
  poleHorizontalPhase (placed (g.frame (poleUnitLabel z)).chart)
    (polarRulerGenerator c.material U) c.spatial (Real.cos z.val.1) y v

/-- Recover a physical ordered partial at the original chart and original
lifted mark from the scalar normalized developed germ, with the deck shift
retained. The only regularity input is that of the normalized germ. -/
theorem pole_phase_word_at_mark {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (z : shellStrip) (θ : ℝ) (k : ℤ) (wind : θ+(k:ℝ)*(2*Real.pi)=z.val.2)
    (w : List (Fin 2)) (v : Fin 2) :
    let r := Real.sin z.val.1
    let x : P := ![0,θ]
    let A := fun y => r⁻¹ * poleDevelopedCartesian g (poleZoomLabel r (Real.cos z.val.1) k (sliceMap y)) v
    ContDiffAt ℝ w.length A x →
      ContDiffAt ℝ w.length (poleShellHorizontalComponent g z v) (poleShellPlanarPoint z) ∧
      poleLogWord w A x = (r⁻¹*r^w.length)*polePlaneWord w (poleShellHorizontalComponent g z v) (poleShellPlanarPoint z) := by
  intro r x A reg
  let f := poleShellHorizontalComponent g z v
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  have lab := pole_zoom_unit_label z θ k wind
  have germ := pole_zoom_cartesian_germ g pr (Real.cos z.val.1) k x
  dsimp only at germ
  change poleZoomLabel r (Real.cos z.val.1) k (sliceMap x)=poleUnitLabel z at lab
  rw [lab] at germ
  have eq : A =ᶠ[𝓝 x] fun y => r⁻¹*f (r • planar 1 0 y) :=
    germ.mono fun y hy => congrArg (fun b : P => r⁻¹*b v) hy
  have xyz : (![0,0,Real.cos z.val.1]:V)+sliceMap (r • planar 1 0 x)=tubeLogPosition (poleUnitLabel z) := by
    rw [map_smul,←lab];exact (pole_section_restored pr _ k x).symm
  have xy : r • planar 1 0 x=poleShellPlanarPoint z := by
    ext i;have h:=congrFun xyz i.castSucc;fin_cases i <;> exact (zero_add _).symm.trans h
  have smooth := pole_unzoom_regular pr x f w.length (reg.congr_of_eventuallyEq eq.symm)
  rw [←xy]
  exact ⟨smooth, (pole_log_word_congr eq w).self_of_nhds.trans (pole_log_word_pull w _ _ f x smooth)⟩
end
end Ericksen.Plane.Dilation
