import Ericksen.SignedRootQueries

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Polynomial SignType

/-- A list of tests describes an interior point of the bounded interval and
one specified joint sign pattern for the parameter polynomials. -/
def fiberPatternTests {ι j : Type} [Fintype j] (f : j→Polynomial (MvPolynomial ι ℝ)) (s : j→SignType) :
    List (Polynomial (MvPolynomial ι ℝ)×SignType) :=
  ((1-X^2,1)::(Finset.univ.toList.map (fun i=>(f i,s i))))

/-- The cleared interval test and all finite comparisons have precisely their
intended interpretation after arbitrary specialization. -/
theorem fiber_pattern_evaluation {ι j : Type} [Fintype j] (f : j→Polynomial (MvPolynomial ι ℝ)) (s : j→SignType)
    (u : ι→ℝ) (t : ℝ) :
    (∀ a∈(fiberPatternTests f s).map (fun a=>(specializeFiber u a.1,a.2)),sign (a.1.eval t)=a.2) ↔
      t∈Ioo (-1:ℝ) 1 ∧ ∀ i,sign ((specializeFiber u (f i)).eval t)=s i := by
  simp [fiberPatternTests,specializeFiber,sign_eq_one_iff]
  exact fun _=>abs_lt


/-- Specialization commutes with construction of the wall and derivative
sample, including parameters at which a factor vanishes identically. -/
theorem fiber_sample_specialization {ι j : Type} (u : ι→ℝ) (A : Finset j) (f : j→Polynomial (MvPolynomial ι ℝ)) :
    let H:=fiberWallPolynomial A f
    let h:=fiberWallPolynomial A (fun i=>specializeFiber u (f i))
    specializeFiber u (H*H.derivative)=h*h.derivative := by
  have eq : specializeFiber u (fiberWallPolynomial A f)=fiberWallPolynomial A (fun i=>specializeFiber u (f i)) := by
    simp [specializeFiber,fiberWallPolynomial,Polynomial.map_prod]
  simp only [specializeFiber,Polynomial.map_mul,←Polynomial.derivative_map] at *
  rw [eq]

/-- All bounded joint sign patterns of a parameter family agree whenever
the finitely many root counts for wall subsets and sign assignments agree. -/
theorem bounded_patterns_control (query : parametricRootQueries) {ι j : Type} [Fintype ι] [Fintype j]
    (f : j→Polynomial (MvPolynomial ι ℝ)) :
    finiteSignControl (fun u (s : j→SignType)=>∃ t∈Ioo (-1:ℝ) 1,∀ i,sign ((specializeFiber u (f i)).eval t)=s i) := by
  classical
  let cnt (a : Finset j × (j→SignType)) (u : ι→ℝ) :=
    let H:=fiberWallPolynomial a.1 f
    restrictedRootQuery (specializeFiber u (H*H.derivative)) (specializeFiber u 1)
      ((fiberPatternTests f a.2).map (fun k=>(specializeFiber u k.1,k.2)))
  have ctrl (a) : finiteSignControl (cnt a):=restricted_query_control query _ _ _
  obtain ⟨T,test⟩:=finite_sign_control_family ctrl
  have iff_count (u : ι→ℝ) (s : j→SignType) :
      (∃ t∈Ioo (-1:ℝ) 1,∀ i,sign ((specializeFiber u (f i)).eval t)=s i) ↔ ∃ A,0<cnt (A,s) u := by
    have spec1 : specializeFiber u 1=1:=Polynomial.map_one _
    constructor
    · rintro ⟨x,hx,pattern⟩
      obtain ⟨A,_,t,ht,r,eq⟩:=subset_root_sign_sample Finset.univ (fun i=>specializeFiber u (f i)) hx
      refine ⟨A,?_⟩
      dsimp only [cnt]
      rw [spec1,←root_pattern_iff_positive,fiber_sample_specialization]
      exact ⟨t,r,(fiber_pattern_evaluation f s u t).mpr ⟨ht,fun i=>(eq i (Finset.mem_univ i)).trans (pattern i)⟩⟩
    · rintro ⟨A,h⟩
      dsimp only [cnt] at h
      rw [spec1,←root_pattern_iff_positive] at h
      obtain ⟨t,_,p⟩:=h
      exact ⟨t,(fiber_pattern_evaluation f s u t).mp p⟩
  refine ⟨T,fun u v h=>funext (fun s=>propext ?_)⟩
  change (∃ t∈Ioo (-1:ℝ) 1,∀ i,sign ((specializeFiber u (f i)).eval t)=s i) ↔ _
  refine (iff_count u s).trans (Iff.trans ?_ (iff_count v s).symm)
  exact exists_congr (fun A=>by rw [show cnt (A,s) u=cnt (A,s) v from congrFun (test u v h) (A,s)])

/-- One real existential quantifier can be eliminated assuming only finite
sign control of the integer signed-root sum. All joint sign determination,
bounded sampling and degenerate specialization cases are discharged. -/
theorem single_projection_of_root_queries (query : parametricRootQueries) : singleSignProjection := by
  classical
  intro ι _ K desc
  obtain ⟨F,hF⟩:=desc
  let f (i : F) := boundedFiberPolynomial (MvPolynomial.optionEquivLeft ℝ ι i.val)
  obtain ⟨T,tests⟩:=bounded_patterns_control query f
  refine ⟨T,fun u v signs=>?_⟩
  have lift (u v : ι→ℝ) (same : ∀ s : F→SignType,
      (∃ t∈Ioo (-1:ℝ) 1,∀ i,sign ((specializeFiber u (f i)).eval t)=s i) ↔
      (∃ t∈Ioo (-1:ℝ) 1,∀ i,sign ((specializeFiber v (f i)).eval t)=s i))
      (h : ∃ x,Option.elim' x u∈K) : ∃ y,Option.elim' y v∈K := by
    obtain ⟨x,hx⟩:=h
    obtain ⟨t,ht,eq⟩:=bounded_parameter_surjective x
    let s (i : F):=sign (MvPolynomial.eval (Option.elim' x u) i.val)
    have pat (i : F) : sign ((specializeFiber u (f i)).eval t)=s i:=by
      change sign (((boundedFiberPolynomial _).map _).eval t)=_
      rw [bounded_option_sign _ _ ht,eq]
    obtain ⟨y,hy,out⟩:=(same s).mp ⟨t,ht,pat⟩
    refine ⟨y/(1-y^2),(hF _ _ (fun p hp=>?_)).mp hx⟩
    exact (out ⟨p,hp⟩).symm.trans (bounded_option_sign p v hy)
  have eq:=tests u v signs
  exact ⟨lift u v (fun s=>Iff.of_eq (congrFun eq s)),lift v u (fun s=>Iff.of_eq (congrFun eq.symm s))⟩

/-- The archived compact power principle follows from signed univariate
root counts alone. -/
theorem compact_power_of_root_queries (query : parametricRootQueries) : compactBasicClosedPower :=
  compact_power_of_single_projection (single_projection_of_root_queries query)

end
end Ericksen.Plane.Dilation
