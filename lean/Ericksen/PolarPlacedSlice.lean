import Ericksen.MarkedPolarShellControl

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open private Ericksen.Plane.planar_smooth from Ericksen.TangentSections

/-- Physical image of the finite section on the angular cover, read from the
actual germ at each point. An integer winding specifies the sheet. -/
def polePlacedSlice {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (δ h : ℝ) (k : ℤ) (x : P) : V := (g.frame (poleZoomLabel δ h k (sliceMap x))).point

/-- One global target section with the prescribed origin, in zoom units. -/
def polePairedSlice {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (δ h : ℝ) (k : ℤ) (o : V) : OrbitSection :=
  {poleSourceSection δ h with origin:=o,position:=fun x=>δ⁻¹ • (polePlacedSlice g δ h k x-o)}

/-- Restoring the target point cancels the recentering and the zoom. -/
theorem pole_paired_restores {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (nz : δ≠0) (h : ℝ) (k : ℤ) (o : V) (x : P) :
    physicalPoint (polePairedSlice g δ h k o) x=polePlacedSlice g δ h k x := by
  change o+δ • (δ⁻¹ • (_-o))=_
  rw [smul_smul,mul_inv_cancel₀ nz,one_smul];abel

/-- On each lifted neighborhood a single physical chart places the whole
source section. The radius of this germ may depend on the scale. -/
theorem pole_placed_slice_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (p : P) :
    polePlacedSlice g δ h k =ᶠ[𝓝 p] placed (g.frame (poleZoomLabel δ h k (sliceMap p))).chart ∘
      physicalPoint (poleSourceSection δ h) := by
  let lab:=poleZoomLabel δ h k ∘ sliceMap
  have ct : Continuous lab:=(pole_zoom_label_continuous ..).comp sliceMap.continuous
  filter_upwards [ct.continuousAt.eventually (g.coherent (lab p))] with x hx
  change placed (g.frame (lab x)).chart (g.frame (lab x)).chart.base.coords=_
  rw [g.mark];exact hx.self_of_nhds.trans (congrArg _ (pole_source_restores pd h k x).symm)

/-- The position of the global target section agrees locally with the
rescaled image under the chart at the center, for any target origin. -/
theorem pole_paired_slice_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) (p : P) :
    (polePairedSlice g δ h k o).position =ᶠ[𝓝 p]
      (poleImageSection (poleSourceSection δ h) (placed (g.frame (poleZoomLabel δ h k (sliceMap p))).chart) o).position := by
  filter_upwards [pole_placed_slice_germ g pd h k p] with x hx
  exact congrArg (fun a : V=>δ⁻¹ • (a-o)) hx

/-- The global finite target displacement is smooth everywhere on the lift.
This is a statement at fixed positive scale. -/
theorem pole_paired_slice_smooth {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) :
    ContDiff ℝ ∞ (polePairedSlice g δ h k o).position := by
  apply contDiff_iff_contDiffAt.mpr;intro x
  let f:=g.frame (poleZoomLabel δ h k (sliceMap x))
  let s:=poleSourceSection δ h
  have src : ContDiff ℝ ∞ s.position:=sliceMap.contDiff.comp (Ericksen.Plane.planar_smooth 1 0)
  have point : ContDiff ℝ ∞ (physicalPoint s):=contDiff_const.add (src.const_smul δ)
  have mark : physicalPoint s x=f.chart.base.coords:=(pole_source_restores pd h k x).trans (g.mark _).symm
  have sm:=f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)
  have ff : ContDiffAt ℝ ∞ (placed f.chart) (physicalPoint s x):=mark.symm ▸ sm
  have reg : ContDiffAt ℝ ∞ (poleImageSection s (placed f.chart) o).position x:=
    ((ff.comp x point.contDiffAt).sub contDiffAt_const).const_smul δ⁻¹
  exact reg.congr_of_eventuallyEq (pole_paired_slice_germ g pd h k o x)

end
end Ericksen.Plane.Dilation
