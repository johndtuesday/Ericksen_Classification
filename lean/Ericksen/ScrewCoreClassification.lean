import Ericksen.ScrewCoreLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The old coordinates of the cubic on the full pitched ideal tangent at a
radial equilibrium. Quantification over the proof of stationarity lets the
physical limiting argument supply it. -/
def screwCoreCubic {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (G H k l : ℝ) (o : E₂₂) : Prop :=
  ∀ rf : screwStateField d G 0 o=0,
    let R := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    ∀ ξ i,(R (R (R ξ))).val (.inl i)= -2*(R (R ξ)).val (.inl i)+(R ξ).val (.inl i)+2*ξ.val (.inl i)

/-- On a single actual exterior representative, identify twenty uniform
core limits with one actual pure state. Check the square-free cubic only on
the old entries of the full pitched ideal tangent at its zero-pitch extension. -/
def screwCoreCalibration {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) : Prop :=
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let k := forceSlope (placed f.chart) s f.chart.base.coords
  let l := forceSlope (inverseCoord f.chart) t f.point
  ∃ u h,∃ hw : ExteriorWitness f s t m A.sectionMap u h,
    ∃ n : PhysicalMeridian s A.sourceCenter h.chart.base.coords,
    let z := canonicalScrewBand h pos inj s t ss A.center hw.2.1 n
    ∃ v : AugmentedIndex → ℝ,v∈actualLocus d G H k l ∧
      (∀ i,uniformRadialLimit univ (fun j r=>z j r (.inl i)) (v i)) ∧
      screwCoreCubic pos inj G H k l (Sum.elim v (fun _=>0))

/-- The earlier sector-and-seven-reading calibration supplies the reduced
tests at the very same physical anchor. -/
theorem prior_calibration_gives_core {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) (ts : t.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) (data : calibratedSourceBand pos inj ss A) :
    screwCoreCalibration pos inj ss A := by
  obtain ⟨u,h,hw,n,o,mem,lim,tg,_⟩ := data
  have core := (canonical_screw_band_spec h pos inj s t ss A.center hw.2.1 n).1
  have coh := based_screw_band_coherent core ss ts A.center
  let v := fun i=>o (.inl i)
  have ext : o=Sum.elim v (fun _=>0) := by
    funext i; cases i with
    | inl i => rfl
    | inr i => exact coherent_screw_limit_zero_pitches pos inj coh lim i
  refine ⟨u,h,hw,n,v,(actual_zero_pitch_iff v).mp (ext ▸ mem),
    (based_limit_iff_core_entries core v).mp (ext ▸ lim),?_⟩
  intro rf
  apply (pitched_split_iff_core_cubic pos inj rf).mp
  have reading : ∀ rf : screwStateField d (dot s.spin s.spin) 0 (Sum.elim v (fun _ : Fin 2=>0))=0,
      screwTangentReading pos inj (dot s.spin s.spin) (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) (Sum.elim v (fun _=>0)) rf := by
    rw [←ext]; exact tg
  obtain ⟨read,faith,_,action⟩ := reading rf
  exact pitched_tangent_splits read faith action

/-- The reduced core calibration forces the six actual Cartesian stationarity
entries at the selected target exterior witness. The proof reads the based
source band on the original chart of that witness. -/
theorem core_calibration_gives_patch {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) (ts : t.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) (data : screwCoreCalibration pos inj ss A) :
    ∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧
      ∀ᶠ x in 𝓝 h.chart.base.coords,∀ i j : Fin 3,i≤j →
        fderiv ℝ (fun z=>pullMetric (placed h.chart) z i j) x s.spin=0 := by
  obtain ⟨u,h,hw,n,v,mem,lim,cubic⟩ := data
  have core := (canonical_screw_band_spec h pos inj s t ss A.center hw.2.1 n).1
  have actual := (actual_zero_pitch_iff v).mpr mem
  rw [←hw.2.2.1,←hw.2.2.2.1] at actual cubic
  obtain ⟨cyl⟩ := cylinder_of_convergent_based_band h pos inj s t ss ts A.center n hw.2.1 core _ actual
    ((based_limit_iff_core_entries core v).mpr lim) (fun rf=>(pitched_split_iff_core_cubic pos inj rf).mpr (cubic rf))
  obtain ⟨b,push⟩ := cylinder_translates_matched_spin h inj cyl s t hw.2.1
  exact ⟨u,h,hw,(material_stationary_iff_six_entries h.chart s.spin).mp (material_stationary_of_translation _ _ b push)⟩

/-- Exact remaining sufficient implication under the archived calibrated
two-screw hypotheses at the original marked germ. -/
def constructScrewCoreCalibration : Prop :=
  ∀ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ (s t : Generator 0) (ss : s.spin≠0),t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t → forwardMatch f s t →
    ∀ {q : V} (m : PhysicalMeridian t q f.point),t.rotation (t.field q)=0 →
    ∀ (A : PhysicalScrewTail f s t m m.positive) (j : Fin 3),
      let k := forceSlope (placed f.chart) s f.chart.base.coords
      let P := screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j
      forceSlope (inverseCoord f.chart) t f.point= -(d j*k) →
      UniformPhysicalScrewJets A P → Nonempty (ExteriorMaterialEigenframe d A.gramMap P) →
      screwCoreCalibration pos inj ss A

/-- The reduced physical core problem is sufficient for the archived exact
exterior patch, hence for cylinder agreement at arbitrary original marks. -/
theorem core_construction_gives_patch (h : constructScrewCoreCalibration) : pitchedTailPatch := by
  intro d f pos inj bound s t ss ts ps pt pm q m axis A j k P slopes jets frame
  exact core_calibration_gives_patch pos inj ss ts A (h f pos inj bound s t ss ts ps pt pm m axis A j slopes jets frame)

/-- The previous full calibration implies the new core construction. -/
theorem prior_construction_gives_core (h : constructSourceBandCalibration) : constructScrewCoreCalibration := by
  intro d f pos inj bound s t ss ts ps pt pm q m axis A j k P slopes jets frame
  exact prior_calibration_gives_core pos inj ss ts A (h f pos inj bound s t ss ts ps pt pm m axis A j slopes jets frame)

/-- With the remaining core construction, every matched angular pair has
a marked cylinder and all its spatial principal twists vanish near the mark,
including pure, pitched and initially axial cases. -/
theorem angular_classification_of_core (data : constructScrewCoreCalibration) {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0)
    (ss : s.spin≠0) (push : forwardMatch f s t) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  by_cases pure : dot s.spin s.translation=0 ∨ dot t.spin t.translation=0
  · exact bounded_one_pure_angular_cylinder f pos inj bound s t ss push pure
  · push_neg at pure
    have ts := (matched_spin_zero_iff f pos inj s t push).not.mp ss
    have pitched (g : Generator 0) (nz : g.spin≠0) (p : dot g.spin g.translation≠0) : 0<pitchSquare g :=
      div_pos (sq_pos_of_ne_zero p) (lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
        (fun e=>nz (dotProduct_self_eq_zero.mp e.symm)))
    obtain ⟨c⟩ := pitched_tail_patch_iff_classification.mp (core_construction_gives_patch data)
      f pos inj bound s t ss ts (pitched s ss pure.1) (pitched t ts pure.2) push
    exact ⟨⟨c⟩,listed_logCylinder_twists_germ f inj c.listed⟩

end
end Ericksen.Plane.CylinderModes
