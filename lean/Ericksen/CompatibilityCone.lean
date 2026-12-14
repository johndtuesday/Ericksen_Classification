import Ericksen.PrincipalFrame
import Ericksen.FrameSelections

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility Matrix
open scoped ContDiff

/-- Appendix G uses three retained lower debts, the 45 unused H rows, and
the commutator components. Differentiation takes place in all 17 variables. -/
def paperIdeal (d : Vec 3) :=
  let r := geometricRhs d
  reducedIdeal (circuit d r) ((Set.range (fun j => lowerDebt d r (retainedLower j)) ∪
    Set.range (fun j => thirdDebt d r (thirdComplement j))) ∪
      {P | ∃ i j k, P = defect (circuit d r) bracketPoly i j k})

theorem paperIdeal_le (d : Vec 3) : paperIdeal d ≤ ideal d := by
  apply Ideal.radical_mono
  apply Ideal.span_mono
  rintro q ⟨P,hP,l,rfl⟩
  refine ⟨P,?_,l,rfl⟩
  rcases hP with ((⟨j,rfl⟩ | ⟨j,rfl⟩) | defect)
  · exact Or.inl (Or.inl ⟨_,rfl⟩)
  · exact Or.inl (Or.inr ⟨_,rfl⟩)
  · exact Or.inr defect

/-- Actual deformation to the paper's fixed-spectrum complex compatibility
zero set. The eigenframe, derivative readings and neighborhood are constructed. -/
theorem actual_compatibility (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose*U z = 1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧ ∀ Q ∈ paperIdeal d,
      MvPolynomial.eval (fun j =>
        (state17 (eigenFrame d U) (measured (eigenFrame d U) d) z j : ℂ)) Q = 0 := by
  obtain ⟨U,N,op,hb,hsub,h⟩ := fixed_spectrum_compatibility c inc d positive distinct fixed
  refine ⟨U,N,op,hb,hsub,?_⟩
  intro z hz
  obtain ⟨ori,orth,diag,sm,vanish⟩ := h z hz
  exact ⟨ori,orth,diag,sm,fun Q hQ => vanish Q (paperIdeal_le d hQ)⟩

end
end Ericksen.Frame
