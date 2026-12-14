import AppendixJ.ResidueTheorem

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (i : Fin A.dim) (δ : Derivation ℂ K K)

/-- A nonzero normalized derivative precludes a nowhere vanishing
scale section. All the polynomial readings would otherwise be constant. -/
theorem scale_has_zero (norm : δ (G.φ (X (F.T.s i))) = 1)
    (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
      ∃ c : ℂ, algebraMap ℂ K c = a) :
    ∃ y, (F.atlas.σ y)⁻¹ ∉ F.atlas.O y := by
  by_contra! inv
  let n := F.T.s i
  have reg (y : ProjectiveReading Z) : G.φ (X n) ∈ G.ring y.q y.x := by
    have r : F.atlas.σ y ^ cylinderWeight n * G.φ (X n) ∈ F.atlas.O y := by
      rw [← show ((G.cover unit).U y).generic (X n) = F.atlas.σ y ^ cylinderWeight n * G.φ (X n)
        from (F.change y).readings n]
      exact (((G.cover unit).U y).ψ (X n)).property
    have p := (F.atlas.O y).mul_mem ((F.atlas.O y).pow_mem (inv y) (cylinderWeight n)) r
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (F.atlas.nz y))] at p
    exact p
  obtain ⟨c,e⟩ := constant _ reg
  change δ (G.φ (X n)) = 1 at norm
  rw [← e,δ.map_algebraMap] at norm
  exact zero_ne_one norm

theorem curve_scale_degree (R : ProjectiveResidues F i δ)
    (gen : PolynomialFractions G.φ) (one : A.dim = 1)
    (norm : δ (G.φ (X (F.T.s i))) = 1)
    (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
      ∃ c : ℂ, algebraMap ℂ K c = a) :
    let D := R.orders gen one
    ∃ T : Finset (ProjectiveReading Z), (∀ y ∉ T, D.ord y (F.atlas.σ y) = 0) ∧
      0 < ∑ y ∈ T, D.ord y (F.atlas.σ y) := by
  let D := R.orders gen one
  have loc := R.places gen one
  obtain ⟨S,h⟩ := scale_support loc
  obtain ⟨y,u⟩ := scale_has_zero F i δ norm constant
  have reg (z) : 0 ≤ D.ord z (F.atlas.σ z) :=
    D.good _ _ (F.atlas.nz z) (F.atlas.sectionReg z)
  have nz : D.ord y (F.atlas.σ y) ≠ 0 := fun e => u (loc.unit y e)
  exact ⟨S,h,Finset.sum_pos' (fun z _ => reg z)
    ⟨y,Classical.byContradiction (fun n => nz (h y n)),lt_of_le_of_ne (reg y) (Ne.symm nz)⟩⟩

end Ericksen.AppendixJ
