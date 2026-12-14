import Ericksen.IsolatedFibreAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace Ericksen.Plane
noncomputable section
open Set DirectSum
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
variable {ι : Type} [Fintype ι]

/-- Lift a finite spanning family of the scheme-theoretic fibre. Each source
element is a scalar combination of lifts modulo the defining ideal and measurement multiples. -/
theorem measurement_fibre_lifts (I : Ideal R) (m : ι→R)
    (finiteFibre : Module.Finite K (R ⧸ (I ⊔ Ideal.span (range m)))) :
    ∃ (b : ℕ) (u : Fin b→R),∀ p : R,∃ (c : Fin b→K) (h : R) (_ : h∈I) (v : ι→R),
      p=(∑ j,c j • u j)+h+∑ j,v j*m j := by
  classical
  let J:=I ⊔ Ideal.span (range m)
  obtain ⟨b,f,span⟩:=Module.Finite.exists_fin (R:=K) (M:=R ⧸ J)
  choose u hu using fun j=>Ideal.Quotient.mk_surjective (f j)
  refine ⟨b,u,?_⟩;intro p
  have mem : Ideal.Quotient.mk J p∈Submodule.span K (range f):=by rw [span];trivial
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp mem
  have eq : (Ideal.Quotient.mkₐ K J) (∑ j,c j • u j)=Ideal.Quotient.mk J p:=by
    simp only [map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk,hu];exact hc
  have diff : p-(∑ j,c j • u j)∈J:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp;rw [map_sub,←eq];exact sub_self _
  obtain ⟨h,hh,k,hk,he⟩:=Submodule.mem_sup.mp diff
  obtain ⟨v,hv⟩:=Ideal.mem_span_range_iff_exists_fun.mp hk
  refine ⟨c,h,hh,v,?_⟩
  change (∑ j,v j*m j)=k at hv
  rw [hv];linear_combination -he

/-- The homogeneous components of finite fibre lifts span the target over the
measurement algebra. The measurements can have different positive degrees,
and the defining ideal can contain nilpotents in the quotient. -/
theorem graded_measurement_finite (G : ℕ→Submodule K R) [GradedAlgebra G]
    (q : R →ₐ[K] A) (onto : Function.Surjective q)
    (hom : ∀ p∈RingHom.ker q.toRingHom,∀ n,GradedAlgebra.proj G n p∈RingHom.ker q.toRingHom)
    (m : ι→R) (w : ι→ℕ) (pos : ∀ j,0<w j) (grade : ∀ j,m j∈G (w j))
    (finiteFibre : Module.Finite K (R ⧸ (RingHom.ker q.toRingHom ⊔ Ideal.span (range m)))) :
    Module.Finite (Algebra.adjoin K (range (q ∘ m))) A := by
  classical
  let B:=Algebra.adjoin K (range (q ∘ m))
  obtain ⟨b,u,lifts⟩:=measurement_fibre_lifts (RingHom.ker q.toRingHom) m finiteFibre
  let T : Finset A:=Finset.univ.biUnion fun j : Fin b=>
    (decompose G (u j)).support.image fun k=>q (GradedAlgebra.proj G k (u j))
  let M:=Submodule.span B (T : Set A)
  have gen (j : Fin b) (n : ℕ) : q (GradedAlgebra.proj G n (u j))∈M:=by
    by_cases h : n∈(decompose G (u j)).support
    · exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨n,h,rfl⟩⟩)
    · have hn : decompose G (u j) n=0:=by simpa using h
      simp [GradedAlgebra.proj_apply,hn]
  have mul_mem (a y : A) (ha : a∈B) (hy : y∈M) : a*y∈M:=M.smul_mem (⟨a,ha⟩ : B) hy
  have all (n : ℕ) : ∀ p : R,q (GradedAlgebra.proj G n p)∈M:=by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p;obtain ⟨c,h,hh,v,eq⟩:=lifts p
      have zh : q (GradedAlgebra.proj G n h)=0:=hom h hh n
      have low (j : ι) : q (GradedAlgebra.proj G n (v j*m j))∈M:=by
        rw [GradedAlgebra.proj_apply,coe_decompose_mul_of_right_mem G n (grade j)]
        split_ifs with le
        · rw [map_mul,mul_comm];apply mul_mem _ _ (Algebra.subset_adjoin ⟨j,rfl⟩)
          exact ih (n-w j) (by have:=pos j;omega) (v j)
        · rw [map_zero];exact M.zero_mem
      simp only [eq,map_add,map_sum,zh,add_zero]
      apply M.add_mem
      · apply M.sum_mem;intro j _
        rw [map_smul,map_smul,Algebra.smul_def]
        exact mul_mem _ _ (B.algebraMap_mem _) (gen j n)
      · exact M.sum_mem fun j _=>low j
  refine ⟨T,eq_top_iff.mpr ?_⟩
  intro a _;obtain ⟨p,rfl⟩:=onto a
  rw [←sum_support_decompose G p,map_sum]
  exact M.sum_mem fun j _=>all j p

end
end Ericksen.Plane
