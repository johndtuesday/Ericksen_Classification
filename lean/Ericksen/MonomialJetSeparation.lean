import Ericksen.TableEightExpansion

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Differentiate an invariant monomial with a constant prefactor.
Truncated subtraction handles either zero exponent without exceptions. -/
theorem monomial_partial_rows (c : ℝ) (m n : ℕ) :
    energyPartial 0 (fun q=>c*invariantMonomial m n q)=(fun q=>(c*m)*invariantMonomial (m-1) n q) ∧
    energyPartial 1 (fun q=>c*invariantMonomial m n q)=(fun q=>(c*n)*invariantMonomial m (n-1) q) := by
  let pr:=fun i : Fin 2=>(ContinuousLinearMap.proj i : Pair→L[ℝ]ℝ)
  have eq (q : Pair) := ((((hasDerivAt_pow m (pr 0 q)).hasFDerivAt.comp q (pr 0).hasFDerivAt).mul ((hasDerivAt_pow n (pr 1 q)).hasFDerivAt.comp q (pr 1).hasFDerivAt)).const_mul c).fderiv
  simp only [Function.comp_apply] at eq
  constructor <;> funext q
  · change fderiv ℝ (fun u=>c*((pr 0 u)^m*(pr 1 u)^n)) q _=_
    rw [eq];simp [invariantMonomial,pr,basisVector];ring
  · change fderiv ℝ (fun u=>c*((pr 0 u)^m*(pr 1 u)^n)) q _=_
    rw [eq];simp [invariantMonomial,pr,basisVector];ring

/-- The nine-jet of any monomial is given by falling factorials in the
two coordinates. This directly differentiates the physical trial laws. -/
theorem monomial_nine_jet (m n : ℕ) (i : Fin 9) (q : Pair) :
    let d:=nineTrialDegrees i
    nineEnergyJet (invariantMonomial m n) i q =
      (m.descFactorial d.1 : ℝ)*(n.descFactorial d.2 : ℝ)*invariantMonomial (m-d.1) (n-d.2) q := by
  dsimp only
  have calcJet (c : ℝ) (k : Fin 9) : nineEnergyJet (fun z=>c*invariantMonomial m n z) k q=
      c*(m.descFactorial (nineTrialDegrees k).1 : ℝ)*(n.descFactorial (nineTrialDegrees k).2 : ℝ)*
        invariantMonomial (m-(nineTrialDegrees k).1) (n-(nineTrialDegrees k).2) q := by
    fin_cases k
    · change (energyPartial 0 (fun z=>c*invariantMonomial m n z)) q=_
      rw [(monomial_partial_rows _ _ _).1]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]
    · change (energyPartial 1 (fun z=>c*invariantMonomial m n z)) q=_
      rw [(monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]
    · change (energyPartial 0 (energyPartial 0 (fun z=>c*invariantMonomial m n z))) q=_
      rw [(monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).1]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
    · change (energyPartial 1 (energyPartial 0 (fun z=>c*invariantMonomial m n z))) q=_
      rw [(monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]
    · change (energyPartial 1 (energyPartial 1 (fun z=>c*invariantMonomial m n z))) q=_
      rw [(monomial_partial_rows _ _ _).2, (monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
    · change (energyPartial 0 (energyPartial 0 (energyPartial 0 (fun z=>c*invariantMonomial m n z)))) q=_
      rw [(monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).1]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
    · change (energyPartial 1 (energyPartial 0 (energyPartial 0 (fun z=>c*invariantMonomial m n z)))) q=_
      rw [(monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
    · change (energyPartial 1 (energyPartial 1 (energyPartial 0 (fun z=>c*invariantMonomial m n z)))) q=_
      rw [(monomial_partial_rows _ _ _).1, (monomial_partial_rows _ _ _).2, (monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
    · change (energyPartial 1 (energyPartial 1 (energyPartial 1 (fun z=>c*invariantMonomial m n z)))) q=_
      rw [(monomial_partial_rows _ _ _).2, (monomial_partial_rows _ _ _).2, (monomial_partial_rows _ _ _).2]
      simp [nineTrialDegrees,Nat.descFactorial,←Nat.sub_add_eq]; ring_nf; simp
  simpa using calcJet 1 i

/-- At an arbitrary strain pair the nine monomial jets separate all
nine spatial coefficient vectors. The conclusion is pointwise and does
not require any particular value or spectral multiplicity at the mark. -/
theorem monomial_jets_separate (q : Pair) (A : Fin 9→V)
    (zero : ∀ k : Fin 9, (∑ i,nineEnergyJet (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2) i q • A i)=0) :
    ∀ i,A i=0 := by
  intro i;ext j
  have eq (k : Fin 9):=congrFun (zero k) j
  have h0:=eq 0;have h1:=eq 1;have h2:=eq 2;have h3:=eq 3;have h4:=eq 4
  have h5:=eq 5;have h6:=eq 6;have h7:=eq 7;have h8:=eq 8
  simp [Fin.sum_univ_succ,monomial_nine_jet,nineTrialDegrees,Nat.descFactorial_succ,
    invariantMonomial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  norm_num [Nat.descFactorial] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp [h0,h1] at h2 h3 h4
  simp [h0,h1,h2,h3,h4] at h5 h6 h7 h8
  fin_cases i <;> assumption

end
end Ericksen.Variable
