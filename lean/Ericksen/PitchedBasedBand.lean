import Ericksen.PitchedSourceDescent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- A based measured band on one specified positive source meridian. Every
local witness uses the same two generators and source axis, has its actual
material base at the indicated point, and retains the two original slopes. -/
def basedScrewBand {d : V} (f : BasedFrame d) (s t : Generator 0) {c : V}
    (m : PhysicalMeridian s c f.chart.base.coords) (z : ℝ → ℝ → E₂₂) : Prop :=
  let X := fun y : P=>z (y 1) (y 0)
  (X =ᶠ[𝓝 (![m.radius,0]:P)] measuredScrewGerm f s t ![m.radius,0]) ∧
    ∀ y : P,0<y 0 → ∃ h : BasedFrame d,h.chart.base.coords=m.atCoord (y 0) (y 1) ∧ forwardMatch h s t ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point ∧
      X =ᶠ[𝓝 y] measuredScrewGerm h s t y

/-- The forward section supplies a measured band on the whole material
meridian, including the germ of the original frame at its mark. -/
theorem based_screw_band_exists {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (motion : forwardMatch f s t) (m : PhysicalMeridian s c f.chart.base.coords) :
    ∃ z,basedScrewBand f s t m z := by
  obtain ⟨S,U,X,_,base,_,each⟩ := physical_source_measured_atlas f pos inj s t ss axis motion m
  have rec (y : P) : (![y 0,y 1]:P)=y := by funext i; fin_cases i <;> rfl
  refine ⟨fun j r=>X ![r,j],?_,?_⟩
  · simpa only [rec] using base
  · intro y py
    obtain ⟨h,pt,pm,fs,bs,_,_,law⟩ := each (⟨y,py⟩ : Domain 0)
    exact ⟨h,pt,pm,fs,bs,by simpa only [rec] using law⟩

/-- One based physical band gives the archived Stage 3 coherence with
a cutoff of zero. The actual source radius and both spin rates are fixed
by its representatives. -/
theorem based_screw_band_coherent {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (ss : s.spin≠0) (ts : t.spin≠0) (axis : s.rotation (s.field c)=0) :
    coherentScrewBand d (dot s.spin s.spin) (dot t.spin t.spin)
      (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) z := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r pr
  intro j
  obtain ⟨h,pt,motion,fs,bs,law⟩ := band.2 (![r,j]:P) pr
  exact ⟨h,s,t,c,pr,ss,ts,rfl,rfl,axis,pt ▸ (m.coordinate_readings pr j).2,motion,fs,bs,law⟩

/-- At every positive source radius and every height the full measured band
is locally C² and solves both scaled meridian equations. -/
theorem based_screw_band_jets {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {y : P} (py : 0<y 0) :
    let X := fun a : P=>z (a 1) (a 0)
    ContDiffAt ℝ 2 X y ∧ ∀ i,fderiv ℝ X y (meridianInputField i y)=screwStateField d (dot s.spin s.spin) i (X y) := by
  obtain ⟨h,_,push,_,_,eq⟩ := band.2 y py
  obtain ⟨reg,fields⟩ := measured_screw_germ_jets h s t y py pos inj push
  exact ⟨reg.congr_of_eventuallyEq eq,fun i=>by rw [eq.fderiv_eq,eq.self_of_nhds]; exact fields i⟩

/-- The two normalized pitch readings on a based band are exactly the
prescribed signed physical pitches divided by material radius for every
positive radius and every real axial height. -/
theorem based_screw_band_pitches {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    {r : ℝ} (pr : 0<r) (j : ℝ) (i : Fin 2) : z j r (.inr i)=screwPitchPair s t i/r := by
  obtain ⟨h,_,_,_,_,eq⟩ := band.2 (![r,j]:P) pr
  exact congrFun eq.self_of_nhds (.inr i)

end
end Ericksen.Plane.CylinderModes
