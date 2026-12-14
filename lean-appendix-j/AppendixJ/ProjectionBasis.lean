import AppendixJ.ProjectionDegree

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

/-- Regard coordinates as elements of the field that they generate. -/
noncomputable def ratioTuple (x : Fin m → K) (i : Fin m) :
    IntermediateField.adjoin ℂ (Set.range x) :=
  ⟨x i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩

theorem ratioTuple_generates (x : Fin m → K) :
    IntermediateField.adjoin ℂ (Set.range (ratioTuple x)) = ⊤ := by
  let E := IntermediateField.adjoin ℂ (Set.range x)
  let T := IntermediateField.adjoin ℂ (Set.range (ratioTuple x))
  have lift (a : K) (ha : a ∈ E) : ∃ z : E, z ∈ T ∧ (z : K) = a := by
    induction ha using IntermediateField.adjoin_induction ℂ with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨ratioTuple x i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self _),rfl⟩
    | algebraMap c => exact ⟨algebraMap ℂ E c,T.algebraMap_mem c,rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu,rfl⟩ := ha
      obtain ⟨v,hv,rfl⟩ := hb
      exact ⟨u+v,T.add_mem hu hv,rfl⟩
    | inv a _ ha =>
      obtain ⟨u,hu,rfl⟩ := ha
      exact ⟨u⁻¹,T.inv_mem hu,rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,hu,rfl⟩ := ha
      obtain ⟨v,hv,rfl⟩ := hb
      exact ⟨u*v,T.mul_mem hu hv,rfl⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,e⟩ := lift a a.property
  exact (show b = a from Subtype.ext e) ▸ hb

variable {G : GenericSlice K Z} {f : Fin (m+1) → P}

/-- The actual projection data include the closed-point condition
and the module assertions on the affine cone and all standard charts. -/
structure FiniteBracketMap (G : GenericSlice K Z) (m : ℕ) extends BracketProjection G m where
  system : BracketSystem Z f
  cone : FiniteConeProjection Z f
  affine : ∀ j, FiniteChartProjection G f j

noncomputable def BracketSystem.project (sys : BracketSystem Z f)
    (gen : PolynomialFractions G.φ) (dim : Algebra.trdeg ℂ K = m)
    (first : G.φ (f 0) ≠ 0) : FiniteBracketMap G m := by
  have ind := (ratios_basis G gen dim sys first).1
  have nz (j : Fin (m+1)) : G.φ (f j) ≠ 0 := by
    cases j using Fin.cases with
    | zero => exact first
    | succ i =>
      intro e
      exact ind.ne_zero i (by simp [sectionRatios,e])
  refine
    { f := f
      weight := sys.scales
      nz := nz
      E := IntermediateField.adjoin ℂ (Set.range (sectionRatios G f))
      t := ratioTuple (sectionRatios G f)
      ratio := fun _ => rfl
      independent := ?_
      generate := ratioTuple_generates _
      finite := ratios_finite G gen sys first
      system := sys
      cone := sys.cone_finite G.gradedCone
      affine := fun j => BracketSystem.chart_finite G sys j (nz j) }
  exact AlgebraicIndependent.of_comp
    (IntermediateField.adjoin ℂ (Set.range (sectionRatios G f))).val ind

theorem finite_bracket_projection [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}
    (A : ConeDifferential Z B) (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) :
    Nonempty (FiniteBracketMap G A.dim) := by
  obtain ⟨f,hf⟩ := projection_system G A cover
  obtain ⟨g,hg,h⟩ := hf.first G
  exact ⟨hg.project gen (slice_trdeg G A gen) h⟩

theorem bracket_projection_exists [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}
    (A : ConeDifferential Z B) (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) :
    Nonempty (BracketProjection G A.dim) := by
  obtain ⟨π⟩ := finite_bracket_projection A gen cover
  exact ⟨π.toBracketProjection⟩

end Ericksen.AppendixJ
