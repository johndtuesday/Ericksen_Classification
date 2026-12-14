import Ericksen.PitchedBandUniqueness
import Ericksen.ScaledBandStationarity
import Ericksen.PitchedSectionStrain

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Choose the unique based solution on the positive source meridian.
Its values outside the physical half-plane are arbitrary. -/
def canonicalScrewBand {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (push : forwardMatch f s t) (m : PhysicalMeridian s c f.chart.base.coords) : ℝ → ℝ → E₂₂ :=
  (based_screw_band_exists f pos inj s t ss axis push m).choose

/-- The chosen band really is based on the original measured germ, and
every other physical construction agrees on all positive radii and heights. -/
theorem canonical_screw_band_spec {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (push : forwardMatch f s t) (m : PhysicalMeridian s c f.chart.base.coords) :
    let z := canonicalScrewBand f pos inj s t ss axis push m
    basedScrewBand f s t m z ∧ ∀ w,basedScrewBand f s t m w → ∀ r,0<r → ∀ j,w j r=z j r := by
  intro z
  have band : basedScrewBand f s t m z := (based_screw_band_exists f pos inj s t ss axis push m).choose_spec
  exact ⟨band,fun _ other=>based_screw_band_unique other band pos inj⟩

/-- On any coherent band, uniform full-state convergence implies that
both measured autonomous fields vanish at the limit. The limit need not be
assumed to belong to the physical state set for this implication. -/
theorem coherent_screw_limit_stationary {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {z : ℝ → ℝ → E₂₂} {o : E₂₂} (band : coherentScrewBand d G H k l z)
    (lim : uniformRadialLimit univ z o) :
    screwStateField d G 0 o=0 ∧ screwStateField d G 1 o=0 := by
  obtain ⟨_,rad,ax⟩ := coherent_screw_band_equations pos inj band
  have one : Tendsto (z 0) atTop (𝓝 o) := fun W hw=>(lim W hw).mono fun r h=>h 0 (mem_univ _)
  exact ⟨radial_limit_is_stationary _ _ (screw_state_field_analytic d G 0 o).continuousAt one (rad.mono fun r h=>h 0),
    whole_height_limit_is_stationary _ _ (screw_state_field_analytic d G 1 o).continuousAt lim ax⟩

/-- Any actual uniform limit has zero pitch coordinates. This follows
from radial stationarity of the limit and the explicit two pitch rows. -/
theorem coherent_screw_limit_zero_pitches {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {z : ℝ → ℝ → E₂₂} {o : E₂₂} (band : coherentScrewBand d G H k l z)
    (lim : uniformRadialLimit univ z o) (i : Fin 2) : o (.inr i)=0 := by
  have v := congrFun (coherent_screw_limit_stationary pos inj band lim).1 (.inr i)
  simpa [screwStateField] using v

/-- A target exterior always contains a representative beyond any specified
material and target radii. Its physical material meridian supplies a based
band even if the originally submitted mark lies on the source axis. -/
theorem exterior_source_band_anchor {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q : V} (m : PhysicalMeridian t q f.point)
    (axis : t.rotation (t.field q)=0) (A : PhysicalScrewTail f s t m m.positive) (C : ℝ) :
    ∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧ C<u.val 0 ∧
      ∃ n : PhysicalMeridian s A.sourceCenter h.chart.base.coords,C<n.radius ∧
        ∃ z,basedScrewBand h s t n z := by
  let cap := max C 1
  obtain ⟨B,bound⟩ := target_radius_from_source_cap (r:=0) f pos s t ss ts axis A.center m cap
  let r := max (max B C) 0+1
  have pr : 0<r := (le_max_right ..).trans_lt (lt_add_one _)
  have above : max B C<r := (le_max_left ..).trans_lt (lt_add_one _)
  let u : Domain 0 := ⟨![r,0],pr⟩
  obtain ⟨h,hw⟩ := exterior_witness_exists f s t m A.sectionMap A.over A.physical u
  let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
  have large : cap<δ := lt_of_not_ge fun e=>(not_le_of_gt ((le_max_left ..).trans_lt above)) (bound u h hw.1 hw.2.1 e)
  have positive : 0<δ := zero_lt_one.trans ((le_max_right C 1).trans_lt large)
  have off : foot s.spin (h.chart.base.coords-A.sourceCenter)≠0 := by
    intro e
    have zero : δ=0 := by simp [δ,orbitRadiusSq,e,dot]
    exact positive.ne' zero
  obtain ⟨n⟩ := physical_meridian_exists s A.sourceCenter h.chart.base.coords ss off
  have base : n.atCoord n.radius 0=h.chart.base.coords := by simpa [PhysicalMeridian.atCoord] using n.based.symm
  have sq := (n.coordinate_readings n.positive 0).2
  rw [base] at sq
  have rad : δ=n.radius := by dsimp [δ]; rw [sq,Real.sqrt_sq n.positive.le]
  exact ⟨u,h,hw,(le_max_right ..).trans_lt above,n,rad ▸ (le_max_left C 1).trans_lt large,
    based_screw_band_exists h pos inj s t ss A.center hw.2.1 n⟩

end
end Ericksen.Plane.CylinderModes
