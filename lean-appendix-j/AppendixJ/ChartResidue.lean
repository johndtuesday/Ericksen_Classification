import AppendixJ.LocalResidue
import AppendixJ.FinitePoles

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)

theorem GenericSlice.scalar_value (G : GenericSlice K Z) (y : ProjectiveReading Z) (c : ℂ) :
    (G.regular y.slice).ρ ⟨_,G.scalar_regular c y⟩ = c := by
  have e : (⟨_,G.scalar_regular c y⟩ : G.ring y.q y.x) = (G.regular y.slice).ψ (C c) :=
    Subtype.ext ((G.switchPivot y.slice).φ.commutes c).symm
  rw [e]
  exact (DFunLike.congr_fun (G.regular y.slice).residue _).trans (eval_C _)

theorem centered_derivative (δ : Derivation ℂ K K) (y : ProjectiveReading Z) :
    δ (chartParameter F i y : K) = δ (F.parameter i y) := by
  let H := G.switchPivot y.slice
  let j := (F.U y).s i
  change δ (H.φ (centeredReading y.x j)) = δ (H.φ (X j))
  rw [centeredReading,map_sub,map_sub,show H.φ (C (y.x j)) = _ from H.φ.commutes (y.x j),
    δ.map_algebraMap,sub_zero]

include gen one in
theorem chartCoordinate_exists (y : ProjectiveReading Z) :
    ∃ U : ResidueCoordinate (G.ring y.q y.x), U.t = chartParameter F i y := by
  let H := G.switchPivot y.slice
  obtain ⟨D,h⟩ := slice_basis_derivations H A (G.chart_fractions y.slice gen) (F.U y)
  have norm : D i (chartParameter F i y : K) = 1 := by
    rw [centered_derivative]
    exact (h i _).trans (((F.U y).dual i i).trans (Pi.single_eq_same i 1))
  refine ⟨⟨chartParameter F i y,G.local_parameter y.slice A (F.U y) (F.V y) (F.same y)
    gen one i,(G.regular y.slice).ρ,G.uniformizer_zero y.slice _,(G.regular y.slice).units,
    fun c => G.scalar_regular c y,G.scalar_value y,D i,norm,?_⟩,rfl⟩
  intro a ha
  exact G.derivative_preserves_ring y.slice (D i)
    (fun j => (h i j).symm ▸ F.reg y j i) ⟨a,ha⟩

noncomputable def chartCoordinate (F : SliceFrames A (G.cover unit))
    (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)
    (y : ProjectiveReading Z) : ResidueCoordinate (G.ring y.q y.x) :=
  (chartCoordinate_exists F gen one i y).choose

theorem chartCoordinate_t (y : ProjectiveReading Z) :
    (chartCoordinate F gen one i y).t = chartParameter F i y :=
  (chartCoordinate_exists F gen one i y).choose_spec

variable (δ : Derivation ℂ K K) (y : ProjectiveReading Z)

theorem chart_chain_rule (a : K) :
    δ a = δ ((chartCoordinate F gen one i y).t : K) * (chartCoordinate F gen one i y).D a := by
  let H := G.switchPivot y.slice
  let U := chartCoordinate F gen one i y
  let c := δ (U.t : K)
  have h (E : Derivation ℂ K K) : E (U.t : K) = E (H.φ (X ((F.U y).s i))) := by
    unfold U
    rw [chartCoordinate_t]
    exact centered_derivative F i E y
  have eq : δ = c • U.D :=
    curve_derivation_unique H A δ (G.chart_fractions y.slice gen) (F.U y) one i _
      (by rw [← h δ,← h (c • U.D),Derivation.smul_apply,U.normalized,smul_eq_mul,mul_one])
  exact DFunLike.congr_fun eq a

theorem chart_speed_ne_zero (norm : δ (G.φ (X (F.T.s i))) = 1) :
    δ ((chartCoordinate F gen one i y).t : K) ≠ 0 := by
  intro z
  have eq := chart_chain_rule F gen one i δ y (G.φ (X (F.T.s i)))
  rw [norm,z,zero_mul] at eq
  exact one_ne_zero eq

noncomputable def chartResidue (F : SliceFrames A (G.cover unit))
    (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)
    (δ : Derivation ℂ K K) (y : ProjectiveReading Z) : K →ₗ[ℂ] ℂ :=
  (chartCoordinate F gen one i y).residue δ

variable (norm : δ (G.φ (X (F.T.s i))) = 1)
include norm

theorem chartResidue_regular (a : K) (h : a ∈ G.ring y.q y.x) :
    chartResidue F gen one i δ y (δ (F.parameter i y) * a) = 0 := by
  have e := (chartCoordinate F gen one i y).residue_regular δ
    (chart_speed_ne_zero F gen one i δ y norm) a h
  rw [chartCoordinate_t,centered_derivative] at e
  exact e

theorem chartResidue_simple :
    logValue δ (chartResidue F gen one i δ y) (chartParameter F i y : K) = 1 := by
  rw [← chartCoordinate_t F gen one i y]
  exact (chartCoordinate F gen one i y).residue_simple δ (chart_speed_ne_zero F gen one i δ y norm)

theorem chartResidue_exact (a : K) : chartResidue F gen one i δ y (δ a) = 0 :=
  (chartCoordinate F gen one i y).residue_exact δ (chart_speed_ne_zero F gen one i δ y norm)
    (chart_chain_rule F gen one i δ y) a

end Ericksen.AppendixJ
