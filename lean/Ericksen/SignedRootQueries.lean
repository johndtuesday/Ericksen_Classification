import Ericksen.BoundedPolynomialFiber

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Polynomial SignType

/-- A parameter-dependent value is determined by a finite list of real
polynomial coefficient signs. The codomain need not be ordered or finite. -/
def finiteSignControl {ι β : Type} (f : (ι→ℝ)→β) : Prop :=
  ∃ T : Finset (MvPolynomial ι ℝ),∀ u v,
    (∀ p∈T,sign (MvPolynomial.eval u p)=sign (MvPolynomial.eval v p)) → f u=f v

/-- One common list of coefficient tests controls a finite number of
parameter functions simultaneously. -/
theorem finite_sign_control_family {ι κ β : Type} [Fintype κ] {f : κ→(ι→ℝ)→β}
    (h : ∀ j,finiteSignControl (f j)) : finiteSignControl (fun u j=>f j u) := by
  classical
  choose T law using h
  refine ⟨Finset.univ.biUnion T,fun u v signs=>funext (fun j=>law j u v (fun p hp=>signs _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩)))⟩

/-- Uniform parameter specialization of a polynomial in one root variable. -/
def specializeFiber {ι : Type} (u : ι→ℝ) (p : Polynomial (MvPolynomial ι ℝ)) : Polynomial ℝ :=
  p.map (MvPolynomial.eval u)

/-- The signed root query sums the sign of a test over the distinct real
roots of a wall polynomial. The zero wall has empty root list by convention. -/
def realRootQuery (h q : Polynomial ℝ) : ℤ :=
  ∑ t∈h.roots.toFinset,(sign (q.eval t):ℤ)

/-- Finite coefficient-sign determination of a single signed root query,
for arbitrary polynomials with real polynomial parameters. -/
def parametricRootQueries : Prop :=
  ∀ {ι : Type} [Fintype ι] (h q : Polynomial (MvPolynomial ι ℝ)),
    finiteSignControl (fun u=>realRootQuery (specializeFiber u h) (specializeFiber u q))

/-- The restricted query retains only roots matching all listed sign tests,
counting a repeated real root once. -/
def restrictedRootQuery (h q : Polynomial ℝ) (tests : List (Polynomial ℝ×SignType)) : ℤ :=
  ∑ t∈h.roots.toFinset,if ∀ a∈tests,sign (a.1.eval t)=a.2 then (sign (q.eval t):ℤ) else 0

/-- Ternary sign interpolation for adjoining a single comparison. Twice
the new signed root count is an integer combination of three old queries. -/
theorem restricted_query_step (h q p : Polynomial ℝ) (s : SignType)
    (tests : List (Polynomial ℝ×SignType)) :
    2*restrictedRootQuery h q ((p,s)::tests)=
      (if s=0 then 2*restrictedRootQuery h q tests-2*restrictedRootQuery h (q*p*p) tests
       else restrictedRootQuery h (q*p*p) tests+(s:ℤ)*restrictedRootQuery h (q*p) tests) := by
  classical
  unfold restrictedRootQuery
  cases s <;> simp only [reduceCtorEq,if_false,if_true,List.forall_mem_cons,eval_mul,sign_mul,SignType.coe_mul]
  all_goals
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases rest : ∀ a∈tests,sign (a.1.eval t)=a.2
    all_goals cases hs : sign (p.eval t) <;> simp [hs,rest] <;> split_ifs <;> ring

/-- Signed root query control determines every sign-restricted query,
including counts for arbitrary partial or complete joint sign assignments. -/
theorem restricted_query_control (query : parametricRootQueries) {ι : Type} [Fintype ι]
    (h : Polynomial (MvPolynomial ι ℝ)) (tests : List (Polynomial (MvPolynomial ι ℝ)×SignType))
    (q : Polynomial (MvPolynomial ι ℝ)) :
    finiteSignControl (fun u=>restrictedRootQuery (specializeFiber u h) (specializeFiber u q)
      (tests.map (fun a=>(specializeFiber u a.1,a.2)))) := by
  classical
  induction tests generalizing q with
  | nil=>
    simpa [restrictedRootQuery,realRootQuery] using query h q
  | cons a tests ih=>
    obtain ⟨p,s⟩:=a
    obtain ⟨A,hA⟩:=ih q
    obtain ⟨B,hB⟩:=ih (q*p)
    obtain ⟨C,hC⟩:=ih (q*p*p)
    refine ⟨A∪B∪C,fun u v signs=>?_⟩
    have eA:=hA u v (fun a ha=>signs _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
    have eB:=hB u v (fun a ha=>signs _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
    have eC:=hC u v (fun a ha=>signs _ (Finset.mem_union_right _ ha))
    simp only [specializeFiber,Polynomial.map_mul] at eB eC
    have rec (w : ι→ℝ):=restricted_query_step (specializeFiber w h) (specializeFiber w q) (specializeFiber w p) s
      (tests.map (fun a=>(specializeFiber w a.1,a.2)))
    apply (mul_right_inj' (by decide : (2:ℤ)≠0)).mp
    simp only [List.map_cons]
    rw [rec u,rec v]
    dsimp only at eA eB eC
    rw [eA]
    simp only [specializeFiber] at *;rw [eB,eC]


/-- With test polynomial one, positivity of the restricted query is exactly
existence of a distinct real root satisfying the requested signs. -/
theorem root_pattern_iff_positive (h : Polynomial ℝ) (tests : List (Polynomial ℝ×SignType)) :
    (∃ t∈h.roots.toFinset,∀ a∈tests,sign (a.1.eval t)=a.2) ↔ 0<restrictedRootQuery h 1 tests := by
  classical
  simp only [restrictedRootQuery,eval_one,sign_pos zero_lt_one,SignType.coe_one]
  constructor
  · rintro ⟨t,ht,pattern⟩
    apply Finset.sum_pos' (fun _ _=>by split_ifs <;> decide)
    exact ⟨t,ht,by rw [if_pos pattern];decide⟩
  · intro pos
    by_contra no
    have zero : (∑ t∈h.roots.toFinset,if ∀ a∈tests,sign (a.1.eval t)=a.2 then (1:ℤ) else 0)=0:=by
      apply Finset.sum_eq_zero;intro t ht
      exact if_neg (fun all=>no ⟨t,ht,all⟩)
    omega

end
end Ericksen.Plane.Dilation
