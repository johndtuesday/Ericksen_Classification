import Ericksen.PitchedSpectralJetTests

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Shifting once by the inverse-radius weight turns the cubic into
a quadratic on the image of A+I. This checks the repeated pitch weight
without assuming a direct-sum decomposition of physical tangents. -/
theorem radial_split_iff_shifted_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) :
    radialSplit A ↔ ∀ u,let w := A u+u; A (A w)+A w=(2:ℝ) • w := by
  rw [radial_split_iff_cubic]
  constructor
  · intro h u
    simp only [map_add,h,map_smul,smul_add]; module
  · intro h u
    have q := h u
    dsimp only at q
    simp only [map_add,smul_add] at q
    linear_combination (norm := module) q

/-- The shifted tangent has zero pitch variations and its observed jet
solves all homogeneous linearized pressure and characteristic-pencil
equations. This holds on the full enlarged ideal tangent at either slope. -/
theorem shifted_tangent_homogeneous_tests {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (v : AugmentedIndex → ℝ) (rf : screwStateField d G 0 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let w := A u+u
    let J := screwCartesianJet d G 1
    let h := fderiv ℝ J o w.val
    (∀ i : Fin 2,w.val (.inr i)=0) ∧
      (∀ row,fderiv ℝ (pressureJetRow G row) (J o) h=0) ∧
      ∀ μ a b c,fderiv ℝ (screwPencilTest μ a b c) (J o) h=0 := by
  intro o A w J h
  have zero (i : Fin 2) : w.val (.inr i)=0 := by
    have neg := pitched_operator_pitch_entries pos inj 0 rf u i
    change (A u).val (.inr i)+u.val (.inr i)=0
    simp at neg
    rw [show (A u).val (.inr i)=_ from neg,neg_add_cancel]
  refine ⟨zero,fun row=>?_,fun μ a b c=>pitched_pencil_first_variation pos inj v w μ a b c⟩
  simpa only [zero,zero_mul,add_zero] using pitched_pressure_first_variation pos inj v w row

/-- At a pure actual center the two-root equation on the shifted tangent
can be tested in the Cartesian jet alone. The two omitted pitch coordinates
of the shifted vector and its radial iterates are identically zero. -/
theorem pitched_split_iff_shifted_jet {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) :
    let o := pureCoreInclusion v
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    radialSplit A ↔ ∀ u,let w := A u+u
      fderiv ℝ (screwCartesianJet d G 1) o (A (A w)+A w-(2:ℝ) • w).val=0 := by
  intro o A
  have test := pitched_split_iff_cartesian_jet_test pos inj mem rf
  change radialSplit A ↔ _ at test
  rw [test]
  have eq (u) : A (A (A u+u))+A (A u+u)-(2:ℝ) • (A u+u)=radialCubicResidual A u := by
    simp only [radialCubicResidual,map_add,smul_add]; module
  simp only [eq]; rfl

/-- A finite collection of linearized identities which vanish on the
actual locus can certify the square-free radial polynomial by row
combinations in the ambient 22 coordinates. No tangent parametrization,
integration, or nonsingularity of the chosen rows is required. -/
theorem pitched_cubic_of_finite_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o : E₂₂} (rf : screwStateField d G 0 o=0)
    {n : ℕ} (rows : Fin n → E₂₂ → ℝ) (ana : ∀ i,AnalyticAt ℝ (rows i) o)
    (van : ∀ i,∀ᶠ x in 𝓝[screwLocus d G H k l] o,rows i x=0)
    (coeff : AugmentedIndex → Fin n → ℝ)
    (cert : ∀ (x : E₂₂) i,radialCubicResidual (fderiv ℝ (screwStateField d G 0) o) x (.inl i)=
      ∑ a,coeff i a * fderiv ℝ (rows a) o x) :
    radialSplit (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap := by
  apply (pitched_split_iff_core_cubic pos inj rf).mpr
  intro u i
  have key := cert u.val i
  have zero (a) := u.property (rows a) (ana a) (van a)
  simp only [zero,mul_zero,Finset.sum_const_zero] at key
  exact sub_eq_zero.mp key

/-- It suffices to check the quadratic with roots -2 and +1 on the
Cartesian jet of each image vector (A+I)u at a stationary calibrated
physical cylinder. Both pressure branches are included. -/
def shiftedCylinderTest : Prop :=
  ∀ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ {G H k l : ℝ} {v},cylinderWitnessMark d G H k l v →
      (∃ i : Fin 3,l= -(d i*k) ∧ readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)) →
      let o := pureCoreInclusion v
      screwStateField d G 1 o=0 → ∀ rf : screwStateField d G 0 o=0,
      let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
      ∀ u,let w := A u+u
        fderiv ℝ (screwCartesianJet d G 1) o (A (A w)+A w-(2:ℝ) • w).val=0

/-- The shifted test is equivalent to the joint-jet cubic test and
therefore supplies the archived material-band calibration. -/
theorem shifted_cylinder_test_iff : shiftedCylinderTest ↔ stationaryCylinderJetTest := by
  constructor <;> intro h d pos inj bound G H k l v w cal o zf rf
  · exact (pitched_split_iff_cartesian_jet_test pos inj (witnessedMark_actual w) rf).mp
      ((pitched_split_iff_shifted_jet pos inj (witnessedMark_actual w) rf).mpr (h pos inj bound w cal zf rf))
  · exact (pitched_split_iff_shifted_jet pos inj (witnessedMark_actual w) rf).mp
      ((pitched_split_iff_cartesian_jet_test pos inj (witnessedMark_actual w) rf).mpr (h pos inj bound w cal zf rf))

end
end Ericksen.Plane.CylinderModes
