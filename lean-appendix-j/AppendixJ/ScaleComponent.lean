import AppendixJ.ScaleCoframe

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Evaluation on the component quotient at a closed point of a
subfamily. The closed point will be obtained by specialization. -/
theorem chart_evaluation (I : Ideal P) (x : Fin 17 → ℂ) (hit : x ∈ zeroLocus I) :
    ∃ χ : (P ⧸ I) →ₐ[ℂ] ℂ, ∀ f, χ (Ideal.Quotient.mkₐ ℂ I f) = eval x f := by
  let e : P →ₐ[ℂ] ℂ := { eval x with commutes' := fun r => eval_C r }
  exact ⟨Ideal.Quotient.liftₐ I e (fun p hp => hit p hp),fun _ => rfl⟩

variable {K Y R : Type*} [Field K] [CharZero K] [Algebra ℂ K] [CommRing R]
variable {m : ℕ} {S : ScaleAtlas K Y m} {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}

/-- All members of the chosen punctured family have the same two ranks. -/
def FixedRanks (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) : Prop :=
  ∀ x ∈ zeroLocus Z, x ≠ 0 → ∀ y ∈ zeroLocus Z, y ≠ 0 →
    (B.map (eval y)).rank = (B.map (eval x)).rank ∧
    (withEuler (B.map (eval y)) (jetEuler y)).rank =
      (withEuler (B.map (eval x)) (jetEuler x)).rank

/-- Conditional J.S2 on a component of the seventeen-coordinate ring.
Use one pointwise coframe on the punctured family for all three cases.
An immersion identifies the generic tangent columns. The moving branch
requires the regular chart cover, upper-dimensional intersection theory,
and scalar curve geometry, only in their respective dimensions. -/
theorem component_meets_cylinder {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal P) [I.IsPrime] (Z : Ideal P) (sub : I ≤ Z)
    (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (tests : CenterPivot I s u)
    (D : Fin 3 → Derivation ℂ (P ⧸ I) (P ⧸ I)) (E : Derivation ℂ (P ⧸ I) (P ⧸ I))
    (B : Matrix (Fin 17) (Fin 3) P)
    (columns : fieldMatrix (Ideal.Quotient.mkₐ ℂ I) D = B.map (Ideal.Quotient.mkₐ ℂ I))
    (euler : ∀ i, E (Ideal.Quotient.mkₐ ℂ I (X i)) = Ideal.Quotient.mkₐ ℂ I (eulerRows i))
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, ⁅D i,D j⁆ f = ∑ n, Ideal.Quotient.mkₐ ℂ I (bracketRow X i j n) * D n f)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
    (fixed : FixedRanks Z B)
    (φ : P →ₐ[ℂ] K) (imm : ChartImmersion Z B φ.toRingHom A h)
    (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (cover : (spatialRows A h).rank = 2 → FlagCover S A h)
    (inter : (spatialRows A h).rank = 2 → IntersectionInput R S A h)
    (curve : (spatialRows A h).rank = 2 → m = 1 →
      ∃ G : CurveRealization S A h, BracketReadings B φ G.F) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I := by
  obtain ⟨i,ni⟩ := imm.nonvertex
  obtain ⟨x,sp,n⟩ := closed_specialization φ.toRingHom _ ni
  rw [eval_X] at n
  have nx : x ≠ 0 := fun e => n (congrFun e i)
  have z : x ∈ zeroLocus Z := fun _ hp => (imm.hit.trans sp) hp
  have hit := zeroLocus_anti_mono sub z
  obtain ⟨χ,e⟩ := chart_evaluation I x hit
  let π := Ideal.Quotient.mkₐ ℂ I
  have mat : (fieldMatrix π D).map χ = B.map (eval x) := by
    unfold π
    rw [columns]
    ext a b
    exact e _
  have wt (j) : χ (E (π (X j))) = jetEuler x j := by
    unfold π
    rw [euler,e]
    simp [eulerRows,jetEuler]
  have lie (j k f) : χ (⁅D j,D k⁆ f) = ∑ t, constantCoeff x j k t * χ (D t f) := by
    have ev : eval x ∘ X = x := funext fun _ => eval_X _
    rw [br,map_sum]
    simp only [map_mul,e,bracket_row_eval,ev]
  have eq : SpatialCoframe s u x ((fieldMatrix π D).map χ) := mat.symm ▸ co x z nx
  have cmp : RankComparison A h x ((fieldMatrix π D).map χ) := by
    rw [mat]
    exact rank_comparison_of_immersion imm (fixed x z nx)
  have move (two : (spatialRows A h).rank = 2) : MovingInputs R S A h s u := by
    refine ⟨cover two,inter two,fun dim => ?_⟩
    obtain ⟨G,H⟩ := curve two dim
    exact ⟨G,closed_coframe_transfer G H imm.hit imm.nonvertex co⟩
  obtain ⟨r,a,b,ne,hx,_⟩ := oversized_cylinder_incidence spec I stable large tests π
    Ideal.Quotient.mk_surjective χ D E x hit nx wt hom lie eq T rk cmp move
  exact ⟨r,a,b,ne,hx ▸ z,hx ▸ hit⟩

end Ericksen.AppendixJ
