import Ericksen.MixedPitchSubspace
import Ericksen.ScrewTangentJetReading

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Apply the radial polynomial with roots -2, -1 and +1. -/
def radialCubicResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) (u : E) : E :=
  A (A (A u)) - ((-2:ℝ) • A (A u) + A u + (2:ℝ) • u)

/-- The Cartesian jet detects the entire cubic residual on the enlarged
ideal tangent. The two pitch components of the residual vanish identically. -/
theorem pitched_split_iff_cartesian_jet_test {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) :
    let o := pureCoreInclusion v
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    radialSplit A ↔ ∀ ξ,fderiv ℝ (screwCartesianJet d G 1) o (radialCubicResidual A ξ).val=0 := by
  intro o A
  rw [radial_split_iff_cubic]
  constructor
  · intro h ξ
    simp [radialCubicResidual,h]
  · intro test ξ
    let u := radialCubicResidual A ξ
    have pitch (η) (i : Fin 2) : (A η).val (.inr i)= -η.val (.inr i) := by
      simpa using pitched_operator_pitch_entries pos inj (G:=G) (H:=H) (k:=k) (l:=l) 0 rf η i
    have zero (i : Fin 2) : u.val (.inr i)=0 := by
      change (A (A (A ξ))).val (.inr i)-(-2*(A (A ξ)).val (.inr i)+(A ξ).val (.inr i)+2*ξ.val (.inr i))=0
      simp only [pitch]; ring
    let J := pitchedJetReading d G
    have dJ := (pitched_jet_reading_analytic d G o).differentiableAt.hasFDerivAt
    have jet : fderiv ℝ J o u.val=0 := by
      apply Prod.ext
      · exact (DFunLike.congr_fun dJ.fst.fderiv u.val).symm.trans (test ξ)
      · funext i
        have e := (hasFDerivAt_pi'.mp dJ.snd i).fderiv
        change fderiv ℝ (ContinuousLinearMap.proj (.inr i) : E₂₂ →L[ℝ] ℝ) o=_ at e
        rw [(ContinuousLinearMap.proj (.inr i) : E₂₂ →L[ℝ] ℝ).fderiv] at e
        exact (DFunLike.congr_fun e u.val).symm.trans (zero i)
    have inv := pitched_tangent_jet_left_inverse pos inj mem
    dsimp only at inv
    rw [←pure_core_inclusion_apply] at inv
    have id := inv u
    change fderiv ℝ (decodePitchedJet d G (directionMatrix G v).transpose) (J o) (fderiv ℝ J o u.val)=u.val at id
    rw [jet,map_zero] at id
    exact sub_eq_zero.mp (show u=0 from Subtype.ext id.symm)

/-- A fixed-data obligation at stationary calibrated pure cylinder marks.
It concerns only the Cartesian third-jet variation of the radial cubic
on the full pitch-varying ideal tangent, including zero-slope cylinders. -/
def stationaryCylinderJetTest : Prop :=
  ∀ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ {G H k l : ℝ} {v},cylinderWitnessMark d G H k l v →
      (∃ i : Fin 3,l= -(d i*k) ∧ readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)) →
      let o := pureCoreInclusion v
      screwStateField d G 1 o=0 → ∀ rf : screwStateField d G 0 o=0,
      let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
      ∀ ξ,fderiv ℝ (screwCartesianJet d G 1) o (radialCubicResidual A ξ).val=0

/-- The finite-cylinder tangent test supplies the archived calibration at
an actual target witness even if the original source mark is axial. Uniform
convergence and both stationarity equations are conclusions of the band laws. -/
theorem stationary_jet_test_gives_core (test : stationaryCylinderJetTest) : constructScrewCoreCalibration := by
  intro d f pos inj bound s t ss ts ps pt push q m axis A j k P slopes jets frame
  obtain ⟨u,h,hw,_,n,_,_⟩ := exterior_source_band_anchor f pos inj s t ss ts m axis A 0
  have band := (canonical_screw_band_spec h pos inj s t ss A.center hw.2.1 n).1
  obtain ⟨v,w,cal,lim⟩ := based_band_uniform_cylinder_limit pos inj bound ss ts A.center band
  have coh := based_screw_band_coherent band ss ts A.center
  have fixed := coherent_screw_limit_stationary pos inj coh lim
  rw [hw.2.2.1,hw.2.2.2.1] at w cal
  refine ⟨u,h,hw,n,v,witnessedMark_actual w,(based_limit_iff_core_entries band v).mp lim,?_⟩
  rw [←pure_core_inclusion_apply] at fixed ⊢
  intro rf
  apply (pitched_split_iff_core_cubic pos inj rf).mp
  exact (pitched_split_iff_cartesian_jet_test pos inj (witnessedMark_actual w) rf).mpr
    (test pos inj bound w cal fixed.2 rf)

/-- The single stationary cylinder test implies the marked angular
classification and the vanishing of all three twists as germs. -/
theorem angular_classification_of_stationary_jet_test (test : stationaryCylinderJetTest) {d : V}
    (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 :=
  angular_classification_of_core (stationary_jet_test_gives_core test) f pos inj bound s t ss push

/-- For any nontrivial matched Euclidean Killing germ the same tangent
test forces at least one spatial principal twist to vanish at the mark. -/
theorem killing_exclusion_of_stationary_jet_test (test : stationaryCylinderJetTest) {d : V}
    (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d)
    (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0) (push : forwardMatch f s t) :
    ∃ i,principalTwist f.axes i f.point=0 :=
  killing_exclusion_of_core (stationary_jet_test_gives_core test) f pos inj bound s t nz push

end
end Ericksen.Plane.CylinderModes
