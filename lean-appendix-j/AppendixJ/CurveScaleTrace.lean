import AppendixJ.CurveCochain

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)
  (δ : Derivation ℂ K K) (norm : δ (G.φ (X (F.T.s i))) = 1)
  (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
    ∃ c : ℂ, algebraMap ℂ K c = a)

theorem curve_pair_constants (R : ProjectiveResidues F i δ) (a : K) :
    (finite_sum_extension _).choose (fun y => R.res y a) = 0 := by
  obtain ⟨S,h⟩ := R.finite a
  exact (finite_sum_agrees S _ h).trans (R.total a S h)

include gen one norm constant in
theorem curve_pair_scale (R : ProjectiveResidues F i δ) :
    (finite_sum_extension _).choose (fun y => R.res y (F.atlas.g y i)) ≠ 0 := by
  let D := R.orders gen one
  have existsT : ∃ T : Finset (ProjectiveReading Z), (∀ y ∉ T, D.ord y (F.atlas.σ y) = 0) ∧
      0 < ∑ y ∈ T, D.ord y (F.atlas.σ y) := curve_scale_degree F i δ R gen one norm constant
  obtain ⟨T,h,pos⟩ := existsT
  have e (y) : R.res y (F.atlas.g y i) = (D.ord y (F.atlas.σ y) : ℂ) := by
    rw [slice_curve_change F δ one i norm]
    exact (R.tests gen one y).cast_index _
  simp_rw [e]
  rw [finite_sum_agrees T _ (fun y hy => by rw [show D.ord y (F.atlas.σ y) = 0 from h y hy,
    Int.cast_zero]),← Int.cast_sum]
  exact_mod_cast pos.ne'

include one norm in
theorem curve_pair_correction (R : ProjectiveResidues F i δ)
    (c : ProjectiveReading Z → Fin A.dim → K) (hc : ∀ y j, c y j ∈ F.atlas.O y)
    (y : ProjectiveReading Z) : R.res y (logCorrection F.atlas c y i) = 0 := by
  letI : Subsingleton (Fin A.dim) := ⟨fun x z => Fin.ext (by omega)⟩
  rw [logCorrection,vecMul,dotProduct,Fintype.sum_subsingleton _ i,
    slice_curve_coordinate F δ one i norm,mul_comm]
  exact R.regular y _ (hc y i)

include gen one norm constant in
/-- The scale trace in dimension one, from residues and positivity
of the scale divisor. The resulting trace satisfies the full boundary
condition for arbitrary local regular corrections. -/
theorem curve_scale_trace (dim : G.CurveCharts) : Nonempty (ScaleTrace F.atlas) := by
  let R := projectiveResidues F gen one i δ norm dim constant
  obtain ⟨p,_⟩ := scale_has_zero F i δ norm constant
  have pair := curvePair_eval R.res (curve_pair_constants F i δ R) one i p
  refine ⟨⟨curvePair R.res i p,?_,?_⟩⟩
  · rw [pair]
    exact (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (curve_pair_scale F gen one i δ norm constant R)
  · intro b _ k c hc
    have ki : k = i := Fin.ext (by omega)
    rw [pair,ki]
    simp_rw [Function.update_self,curve_pair_correction F one i δ norm R c hc]
    exact (congrArg (algebraMap ℂ K) (map_zero (finite_sum_extension _).choose)).trans (map_zero _)

end Ericksen.AppendixJ
