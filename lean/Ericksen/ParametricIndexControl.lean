import Ericksen.PolynomialIndexSteps

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Polynomial SignType

/-- All coefficient signs, including whether a polynomial becomes identically
zero in a fiber, are determined by finitely many parameter tests. -/
theorem specialized_coefficients_control {ι : Type} (p : Polynomial (MvPolynomial ι ℝ)) :
    finiteSignControl (fun u i=>sign ((specializeFiber u p).coeff i)) := by
  classical
  refine ⟨p.support.image p.coeff,fun u v signs=>funext (fun i=>?_)⟩
  simp only [specializeFiber,coeff_map]
  by_cases hi : i∈p.support
  · exact signs _ (Finset.mem_image_of_mem p.coeff hi)
  · have hz : p.coeff i=0:=not_ne_iff.mp (fun hn=>hi (Polynomial.mem_support_iff.mpr hn));simp [hz]

/-- Coefficient sign agreement fixes the zero, degree, and leading-sign
branches, also at parameter values where the degree drops. -/
theorem polynomial_shape_of_signs {p q : Polynomial ℝ} (h : ∀ i,sign (p.coeff i)=sign (q.coeff i)) :
    (p=0 ↔ q=0) ∧ p.natDegree=q.natDegree ∧ sign p.leadingCoeff=sign q.leadingCoeff := by
  have ze (i) : p.coeff i=0 ↔ q.coeff i=0:=by rw [←sign_eq_zero_iff,h i,sign_eq_zero_iff]
  have supp : p.support=q.support:=by ext i;simp only [Polynomial.mem_support_iff,ne_eq,ze]
  have deg : p.natDegree=q.natDegree:=by simp only [Polynomial.natDegree,Polynomial.degree,supp]
  exact ⟨by simp only [←Polynomial.support_eq_empty,supp],deg,by simpa only [leadingCoeff,deg] using h q.natDegree⟩

/-- Each bounded run of the signed Euclidean recurrence is determined by
finitely many parameter coefficient signs. This is proved for arbitrary
parameter families, including degree drops, common factors and zero inputs. -/
theorem index_steps_sign_control {ι : Type} (k : ℕ) (p q : Polynomial (MvPolynomial ι ℝ)) :
    finiteSignControl (fun u=>indexSteps k (specializeFiber u p) (specializeFiber u q)) := by
  classical
  induction k generalizing p q with
  | zero=>exact ⟨∅,fun _ _ _=>rfl⟩
  | succ k ih=>
    let I:=Fin (p.natDegree+1) × Fin (q.natDegree+1)
    let next (i : I) (u : ι→ℝ) := indexSteps k (specializeFiber u p) (specializeFiber u (indexCancel p q i.1 i.2))
    have each (i:I) : finiteSignControl (next i):=ih .. 
    obtain ⟨A,hA⟩:=finite_sign_control_family each
    obtain ⟨B,hB⟩:=ih q p
    obtain ⟨C,hC⟩:=specialized_coefficients_control p
    obtain ⟨D,hD⟩:=specialized_coefficients_control q
    refine ⟨(A∪B)∪(C∪D),fun u v signs=>?_⟩
    have rec:=hA u v (fun t ht=>signs _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
    have sw:=hB u v (fun t ht=>signs _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
    obtain ⟨zp,dp,sp⟩:=polynomial_shape_of_signs (congrFun (hC u v (fun t ht=>signs _ (Finset.mem_union_right _ (Finset.mem_union_left _ ht)))))
    obtain ⟨zq,dq,sq⟩:=polynomial_shape_of_signs (congrFun (hD u v (fun t ht=>signs _ (Finset.mem_union_right _ (Finset.mem_union_right _ ht)))))
    dsimp only at sw
    change indexSteps (k+1) _ _=indexSteps (k+1) _ _
    rw [indexSteps,indexSteps]
    simp only [zp,zq,dp,dq]
    split_ifs
    · rfl
    · let i : I:=(⟨(specializeFiber v p).natDegree,Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩,
        ⟨(specializeFiber v q).natDegree,Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩)
      simpa only [next,i,index_cancel_specialize] using congrFun rec i
    · simp only [indexEndpoint,dp,dq,sp,sq,sw]

/-- The numerical Sturm–Tarski identity for ordinary univariate real
polynomials. The convention counts distinct real roots, with half the doubled index. -/
def realSturmTarskiIdentity : Prop :=
  ∀ p q : Polynomial ℝ,∀ k : ℕ,indexBudget p (p.derivative*q)≤k →
    indexSteps k p (p.derivative*q)=2*realRootQuery p q

/-- The numerical signed-index formula implies finite control of all
multivariate-parameter root queries by choosing a single symbolic step bound. -/
theorem root_queries_of_sturm_tarski (identity : realSturmTarskiIdentity) : parametricRootQueries := by
  intro ι _ p q
  let b:=p.derivative*q
  let k:=2*(p.natDegree+b.natDegree)+2
  obtain ⟨T,control⟩:=index_steps_sign_control k p b
  refine ⟨T,fun u v signs=>?_⟩
  have be (w : ι→ℝ) : specializeFiber w b=(specializeFiber w p).derivative*specializeFiber w q:=by
    simp [b,specializeFiber,Polynomial.derivative_map]
  have law (w : ι→ℝ) : indexSteps k (specializeFiber w p) (specializeFiber w b)=
      2*realRootQuery (specializeFiber w p) (specializeFiber w q) := by
    rw [be];apply identity
    rw [←be];unfold indexBudget
    have dm : (specializeFiber w p).natDegree≤p.natDegree:=Polynomial.natDegree_map_le
    have dn : (specializeFiber w b).natDegree≤b.natDegree:=Polynomial.natDegree_map_le
    dsimp only [k];split_ifs <;> omega
  have h:=control u v signs
  dsimp only at h
  rw [law u,law v] at h;exact (mul_right_inj' (by decide : (2:ℤ)≠0)).mp h

/-- With the numerical univariate identity, the compact power principle and
therefore the paper's fixed-spectrum estimate have all their premises discharged. -/
theorem compact_power_of_sturm_tarski (identity : realSturmTarskiIdentity) : compactBasicClosedPower :=
  compact_power_of_root_queries (root_queries_of_sturm_tarski identity)

end
end Ericksen.Plane.Dilation
