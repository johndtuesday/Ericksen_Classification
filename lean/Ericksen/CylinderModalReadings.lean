import Ericksen.PitchedCylinderMetricRow

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Ordinary linearized pressure, fixed spectrum and angular-axial
flatness tests on one measured Cartesian jet variation. -/
def homogeneousCylinderRows (d : V) (G : ℝ) (J h : StrainThree) : Prop :=
  (∀ row,fderiv ℝ (pressureJetRow G row) J h=0) ∧
  (∀ μ a b c,fderiv ℝ (screwPencilTest μ a b c) J h=0) ∧ fderiv ℝ (screwGaussRow d) J h=0

/-- Every pitched tangent jet at a calibrated cylinder satisfies the
homogeneous pressure, spectrum and angular-axial flatness tests together. -/
theorem calibrated_tangent_homogeneous_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} {i : Fin 3} (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let J := screwCartesianJet d G 1
    homogeneousCylinderRows d G (J o) (fderiv ℝ J o u.val) :=
  ⟨calibrated_pitched_pressure_kernel pos inj i cal u,pitched_pencil_first_variation pos inj v u,
    pitched_gauss_first_variation pos inj v u⟩

/-- At a joint fixed point both measured ambient derivatives preserve
every genuine ideal tangent direction under all ordered products. -/
theorem pitched_tangent_word_mem {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l : ℝ}
    {o : E₂₂} (fixed : ∀ b,screwStateField d G b o=0) (x : E₂₂) (hx : x∈idealTangent (screwLocus d G H k l) o)
    (w : List (Fin 2)) :
    w.foldl (fun u b=>fderiv ℝ (screwStateField d G b) o u) x∈idealTangent (screwLocus d G H k l) o := by
  induction w generalizing x with
  | nil => exact hx
  | cons b w ih => exact ih _ (pitched_tangent_preserved pos inj b (fixed b) x hx)

/-- To prove the remaining test it is sufficient to certify a linear
identity on ambient directions surviving any chosen finite list of words
in the two linearized fields. The empty word enforces the base rows.
The premise explicitly contains the rank or elimination work still needed. -/
theorem shifted_test_of_modal_rows
    (cert : ∀ {d : V}, (∀ i,0<d i) → Function.Injective d → DimensionBound d →
      ∀ {G H k l : ℝ} {v} (i : Fin 3),cylinderWitnessMark d G H k l v → l= -(d i*k) →
      readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i) →
      let o := pureCoreInclusion v
      (∀ b,screwStateField d G b o=0) →
      let D := fun b=>fderiv ℝ (screwStateField d G b) o
      let J := screwCartesianJet d G 1
      ∃ words : List (List (Fin 2)),∀ x : E₂₂,
        (∀ w∈words,homogeneousCylinderRows d G (J o) (fderiv ℝ J o (w.foldl (fun u b=>D b u) x))) →
        let y := D 0 x+x
        fderiv ℝ J o (D 0 (D 0 y)+D 0 y-(2:ℝ) • y)=0) : shiftedCylinderTest := by
  intro d pos inj bound G H k l v w cal o zf rf A u
  obtain ⟨i,slopes,tensor⟩ := cal
  have fixed (b : Fin 2) : screwStateField d G b o=0 := by fin_cases b; exacts [rf,zf]
  obtain ⟨words,law⟩ := cert pos inj bound i w slopes tensor fixed
  apply law u.val
  intro word _
  exact calibrated_tangent_homogeneous_rows pos inj tensor
    ⟨_,pitched_tangent_word_mem pos inj fixed u.val u.property word⟩

end
end Ericksen.Plane.CylinderModes
