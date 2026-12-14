import Mathlib.Analysis.Polynomial.Basic
import Ericksen.PolynomialLocalSigns

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set Filter Topology SignType

/-- On a root-free open interval the inner one-sided signs at the two
boundary points agree, even when both boundary values are zero. -/
theorem sided_signs_across_interval {p : Polynomial ℝ} (hp : p≠0) {a b : ℝ} (hab : a<b)
    (nz : ∀ t∈Ioo a b,p.eval t≠0) : polyRightSign p a=polyLeftSign p b := by
  obtain ⟨u,eu,hu⟩:=((polynomial_sided_signs hp a).1.and (Ioo_mem_nhdsGT hab)).exists
  obtain ⟨v,ev,hv⟩:=((polynomial_sided_signs hp b).2.and (Ioo_mem_nhdsLT hab)).exists
  rw [←eu,←ev,sign_constant_on_interval p.continuous.continuousOn nz hu hv]

/-- Signed jumps telescope on a bounded interval containing any prescribed
finite list of all distinct interior roots. -/
theorem root_jump_sum_interval {p : Polynomial ℝ} (hp : p≠0) (S : Finset ℝ) (a b : ℝ)
    (hab : a<b) (roots : ∀ t,t∈S ↔ t∈Ioo a b ∧ p.eval t=0) :
    ∑ t∈S,(polyRightSign p t-polyLeftSign p t)=polyLeftSign p b-polyRightSign p a := by
  classical
  induction S using Finset.induction_on_max generalizing a b with
  | h0=>
    have h:=sided_signs_across_interval hp hab (fun t ht z=>Finset.not_mem_empty t ((roots t).mpr ⟨ht,z⟩))
    simp [h]
  | step c S order ih=>
    obtain ⟨hc,_⟩:=(roots c).mp (Finset.mem_insert_self ..)
    have notin : c∉S:=fun h=>(lt_irrefl c) (order c h)
    have sub (t) : t∈S ↔ t∈Ioo a c ∧ p.eval t=0:=by
      constructor
      · intro ht;obtain ⟨⟨lo,_⟩,z⟩:=(roots t).mp (Finset.mem_insert_of_mem ht)
        exact ⟨⟨lo,order t ht⟩,z⟩
      · rintro ⟨ht,z⟩
        exact (Finset.mem_insert.mp ((roots t).mpr ⟨⟨ht.1,ht.2.trans hc.2⟩,z⟩)).resolve_left ht.2.ne
    have tail:=sided_signs_across_interval hp hc.2 (fun t ht z=>by
      rcases Finset.mem_insert.mp ((roots t).mpr ⟨⟨hc.1.trans ht.1,ht.2⟩,z⟩) with eq|mem
      · exact ht.1.ne eq.symm
      · exact (lt_asymm (order t mem)) ht.1)
    rw [Finset.sum_insert notin,ih a c hc.1 sub,tail];ring

/-- Signs at sufficiently large positive arguments equal the leading sign. -/
theorem polynomial_sign_at_top (p : Polynomial ℝ) :
    ∀ᶠ t in atTop,(sign (p.eval t):ℤ)=(sign p.leadingCoeff:ℤ) := by
  by_cases deg : p.natDegree=0
  · have c:=p.eq_C_of_natDegree_eq_zero deg
    filter_upwards with t
    conv_lhs => rw [c,eval_C]
    rw [leadingCoeff,deg]
  have pd:=natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero deg)
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt pd)) with neg|pos
  · filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos pd neg.le).eventually (eventually_lt_atBot (0:ℝ))] with t ht
    rw [sign_neg ht,sign_neg neg]
  · filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg pd pos.le).eventually (eventually_gt_atTop (0:ℝ))] with t ht
    rw [sign_pos ht,sign_pos pos]

/-- Signs at sufficiently negative arguments include the parity of the degree. -/
theorem polynomial_sign_at_bot (p : Polynomial ℝ) :
    ∀ᶠ t in atBot,(sign (p.eval t):ℤ)=(-1)^p.natDegree*(sign p.leadingCoeff:ℤ) := by
  have h:=tendsto_neg_atBot_atTop.eventually (polynomial_sign_at_top (p.comp (-X)))
  simpa [eval_comp,comp_neg_X_leadingCoeff_eq,sign_mul,sign_pow] using h

/-- At a nonroot both one-sided signs are its actual value's sign. -/
theorem sided_signs_at_nonroot {p : Polynomial ℝ} {a : ℝ} (nz : p.eval a≠0) :
    polyRightSign p a=(sign (p.eval a):ℤ) ∧ polyLeftSign p a=(sign (p.eval a):ℤ) := by
  have m : p.rootMultiplicity a=0:=rootMultiplicity_eq_zero nz
  have fac:=(root_unit_spec (show p≠0 by rintro rfl;simp at nz) a).1
  simp only [m,pow_zero,one_mul] at fac
  simp only [polyRightSign,polyLeftSign,m,pow_zero,one_mul,←fac,true_and]

/-- On the whole real line the sum of signed jumps at distinct roots is
the leading sign times the degree-parity endpoint difference. -/
theorem real_root_jump_sum {p : Polynomial ℝ} (hp : p≠0) :
    ∑ t∈p.roots.toFinset,(polyRightSign p t-polyLeftSign p t)=
      (sign p.leadingCoeff:ℤ)-(-1)^p.natDegree*(sign p.leadingCoeff:ℤ) := by
  classical
  let S:=p.roots.toFinset
  have lower : ∀ᶠ a : ℝ in atBot,∀ t∈S,a<t:=(eventually_all_finset S).mpr (fun t _=>eventually_lt_atBot t)
  obtain ⟨a,bottom,sa⟩:=(lower.and (polynomial_sign_at_bot p)).exists
  have upper : ∀ᶠ b : ℝ in atTop,∀ t∈S,t<b:=(eventually_all_finset S).mpr (fun t _=>eventually_gt_atTop t)
  obtain ⟨b,top,sb,ab⟩:=(upper.and ((polynomial_sign_at_top p).and (eventually_gt_atTop a))).exists
  have mem (t) : t∈S ↔ p.eval t=0:=Multiset.mem_toFinset.trans (Polynomial.mem_roots hp)
  have za : p.eval a≠0:=fun z=>lt_irrefl a (bottom a ((mem a).mpr z))
  have zb : p.eval b≠0:=fun z=>lt_irrefl b (top b ((mem b).mpr z))
  have total:=root_jump_sum_interval hp S a b ab (fun t=>⟨fun ht=>⟨⟨bottom t ht,top t ht⟩,(mem t).mp ht⟩,fun h=>(mem t).mpr h.2⟩)
  rw [(sided_signs_at_nonroot za).1,(sided_signs_at_nonroot zb).2,sa,sb] at total
  exact total

end
end Ericksen.Plane.Dilation
