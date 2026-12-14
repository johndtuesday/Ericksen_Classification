import Mathlib.RingTheory.Nullstellensatz
import AppendixJ.ConstantClassification
import AppendixJ.MinorRank
import AppendixJ.HeisenbergSigns

namespace Ericksen.AppendixJ
open MvPolynomial

/-- State slots index the rows. The three spatial derivatives are columns.
The first six equalities unpack qSlot, the last two unpack tSlot. -/
def SelectedDerivatives (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) : Prop :=
  x 9 = F 1 1 ∧ x 10 = F 0 2 ∧ x 11 = F 1 2 ∧ x 12 = F 5 2 ∧
  x 13 = F 6 2 ∧ x 14 = F 8 2 ∧ x 15 = F 9 2 ∧ x 16 = F 13 2

noncomputable def spatialCurvature (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ)
    (w : Fin 3 → ℂ) (i j k l : Fin 3) : ℂ :=
  constantGamma (F.col i) w j k l - constantGamma (F.col j) w i k l +
    constantCurvature x w i j k l

def SpatialFlat (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) (w : Fin 3 → ℂ) : Prop :=
  let R := spatialCurvature x F w
  R 0 1 1 0 = 0 ∧ R 0 2 2 0 = 0 ∧ R 1 2 2 1 = 0 ∧
  R 0 1 2 0 = 0 ∧ R 0 1 2 1 = 0 ∧ R 0 2 1 2 = 0

/-- The pointwise Appendix G equations before any choice of spatial
rank. Only the bracket columns enter the principal parts of the 21 rows. -/
structure SpatialCoframe (s u : ℂ) (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) : Prop where
  selected : SelectedDerivatives x F
  jacobi : ∀ j, constantCoeff (F.col 0) 1 2 j + constantCoeff (F.col 1) 2 0 j +
    constantCoeff (F.col 2) 0 1 j + constantJacobi x j = 0
  curl : ∀ a i j, i < j →
    constantForce (F.col i) a j - constantForce (F.col j) a i = constantCurl x a i j
  first : SpatialFlat x F ![1,1,1]
  second : SpatialFlat x F ![s,1,u]

theorem spatial_zero_of_rank_zero (F : Matrix (Fin 17) (Fin 3) ℂ) (zero : F.rank = 0) :
    F = 0 := by
  ext i j
  by_contra nz
  have det : (F.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact nz
  have low := rank_ge_of_minor F _ _ det
  omega

theorem selected_tail_zero {x : Fin 17 → ℂ} (sel : SelectedDerivatives x 0) :
    ConstantTail x := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := sel
  intro i last
  fin_cases i <;> simp at last <;> assumption

theorem zero_coframe_jet {s u : ℂ} {x : Fin 17 → ℂ} (rows : SpatialCoframe s u x 0) :
    ConstantJet s u x := by
  have col (i : Fin 3) : (0 : Matrix (Fin 17) (Fin 3) ℂ).col i = 0 := rfl
  have coeff (i j k : Fin 3) : constantCoeff 0 i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [constantCoeff]
  have force (a : Fin 2) (j : Fin 3) : constantForce 0 a j = 0 := by
    fin_cases a <;> fin_cases j <;> simp [constantForce]
  have curl (a : Fin 2) (i j : Fin 3) (lt : i < j) : constantCurl x a i j = 0 := by
    simpa [col,force] using (rows.curl a i j lt).symm
  have flat (w : Fin 3 → ℂ) (h : SpatialFlat x 0 w) : ConstantCurvatureZero x w := by
    simpa [SpatialFlat,spatialCurvature,constantGamma,col,coeff,ConstantCurvatureZero] using h
  refine ⟨selected_tail_zero rows.selected,⟨?_,?_⟩,flat _ rows.first,flat _ rows.second⟩
  · intro i; simpa [col,coeff] using rows.jacobi i
  · exact fun a => ⟨curl a 0 1 (by decide),curl a 0 2 (by decide),curl a 1 2 (by decide)⟩

theorem rank_zero_heisenberg {s u : ℂ} (spec : SimpleRuler s 1 u)
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (nz : x ≠ 0) (rows : SpatialCoframe s u x F) (zero : F.rank = 0) :
    ∃ (v w : ℂ) (k : ℂˣ), jointNullCenter s u ![1,v,w] ∧
      x = scale cylinderWeight k (heisenbergState v w) := by
  rw [spatial_zero_of_rank_zero F zero] at rows
  exact (constant_jet_iff_ray spec x).mp ⟨zero_coframe_jet rows,nz⟩

local notation "R" => MvPolynomial (Fin 17) ℂ

/-- The two minor tests needed on a particular component, at normalized
centers lying on it. The selected Jacobian rows must be necessary there.
No condition on another component or on a point off the component is used. -/
def CenterTests (I : Ideal R) (s u : ℝ) (p : Fin 56 → R) : Prop :=
  ∀ v w : ℂ, jointNullCenter s u ![1,v,w] → heisenbergState v w ∈ zeroLocus I →
    (s*u ≠ 1 → (∀ i, p (heisenbergOrdinaryRows i) ∈ I) ∧
      heisenbergMinor p (heisenbergState v w) heisenbergOrdinaryRows heisenbergOrdinaryColumns ≠ 0) ∧
    (s*u = 1 → (∀ i, p (heisenbergProgressionRows i) ∈ I) ∧
      heisenbergMinor p (heisenbergState v w) heisenbergProgressionRows heisenbergProgressionColumns ≠ 0)

/-- A label-independent tangent test. Each normalized center needs one
invertible block on fourteen necessary equations. The choice can depend
on the spectrum and on the center. -/
def CenterPivot (I : Ideal R) (s u : ℝ) : Prop :=
  ∀ v w : ℂ, jointNullCenter s u ![1,v,w] → heisenbergState v w ∈ zeroLocus I →
    ∃ (q : Fin 14 → R) (c : Fin 14 ⊕ Fin 3 ≃ Fin 17), (∀ i, q i ∈ I) ∧
      jacobianBlockValue c (heisenbergState v w) q ≠ 0

theorem center_pivot_of_tests {I : Ideal R} {s u : ℝ} {p : Fin 56 → R}
    (tests : CenterTests I s u p) : CenterPivot I s u := by
  intro v w null hit
  obtain ⟨off,on⟩ := tests v w null hit
  by_cases prog : s*u = 1
  · exact ⟨p ∘ heisenbergProgressionRows,heisenbergProgressionColumns,(on prog).1,(on prog).2⟩
  · exact ⟨p ∘ heisenbergOrdinaryRows,heisenbergOrdinaryColumns,(off prog).1,(off prog).2⟩

/-- The conclusion is about the whole prime component. Scale invariance
brings the normalized point back to that same component. -/
theorem rank_zero_component_bound {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal R) [I.IsPrime] (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (tests : CenterPivot I s u)
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (hit : x ∈ zeroLocus I) (nz : x ≠ 0) (rows : SpatialCoframe s u x F)
    (zero : F.rank = 0) : Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  obtain ⟨v,w,k,null,rfl⟩ := rank_zero_heisenberg spec nz rows zero
  have point := stable k⁻¹ _ hit
  rw [scale_mul,inv_mul_cancel,scale_one] at point
  have inc : I ≤ RingHom.ker (eval (heisenbergState v w)) := fun _ hp => point _ hp
  obtain ⟨q,c,necessary,minor⟩ := tests v w null point
  simpa only [Nat.cast_ofNat] using component_trdeg_of_point_minor c I _ inc q necessary minor

theorem oversized_spatial_rank_pos {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal R) [I.IsPrime] (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (large : 3 < Algebra.trdeg ℂ (R ⧸ I)) (tests : CenterPivot I s u)
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (hit : x ∈ zeroLocus I) (nz : x ≠ 0) (rows : SpatialCoframe s u x F) :
    0 < F.rank := by
  exact Nat.pos_of_ne_zero fun zero => (not_le_of_gt large)
    (rank_zero_component_bound spec I stable tests hit nz rows zero)

end Ericksen.AppendixJ
