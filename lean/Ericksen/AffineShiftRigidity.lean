import Ericksen.SeparatedFunctionProducts
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.Separation.Connected
namespace Ericksen.OneTwist
noncomputable section
open Set
open scoped BigOperators

/-- The squared members of a finite-dimensional family of continuous
functions have a finite independent spanning family chosen from those squares. -/
theorem finite_square_basis {X Z : Type} [TopologicalSpace Z] (q : X → Z → ℂ)
    (cont : ∀ x, Continuous (q x)) (E : Submodule ℂ (Z → ℂ))
    [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E) :
    ∃ (n : ℕ) (f : Fin n → Z → ℂ), LinearIndependent ℂ f ∧ (∀ i, Continuous (f i)) ∧
      ∀ x, ∃ c : Fin n → ℂ, ∀ z, ∑ i, c i * f i z = q x z ^ 2 := by
  classical
  let sq := fun x => q x ^ 2
  let U := Submodule.span ℂ (range sq)
  have fg := (E.fg_iff_finiteDimensional.mpr inferInstance)
  letI := (E*E).fg_iff_finiteDimensional.mp (fg.mul fg)
  have incl : U ≤ E*E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩; simpa [sq,pow_two] using Submodule.mul_mem_mul (mem x) (mem x)
  letI : Module.Finite ℂ U := Submodule.finiteDimensional_of_le incl
  obtain ⟨f,hf,span,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range sq)
  refine ⟨_,f,ind,?_,?_⟩
  · intro i; obtain ⟨x,hx⟩ := hf i
    rw [← hx]; exact (cont x).pow 2
  · intro x
    have hm : sq x ∈ Submodule.span ℂ (range f) := by
      rw [span]; exact Submodule.subset_span (mem_range_self x)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
    exact ⟨c,fun z => by simpa [sq,Finset.sum_apply] using congrFun hc z⟩

/-- For an arbitrary parameter set the two normalized shift coefficients
have finite joint range. The square-product may equal any common function
which is nonzero at a single point. There is no parameter regularity input. -/
theorem finite_affine_shift_pairs {X : Type} {u v : ℝ} (F : ℝ → ℝ)
    (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0) (A B : X → ℝ)
    (q : X → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x))
    (E : Submodule ℂ (Ioo u v → ℂ)) [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E)
    (value : Ioo u v → ℂ) (p : Ioo u v) (hp : value p ≠ 0)
    (law : ∀ x z, q x z ^ 2 * ((F z + A x + B x*z.val : ℝ) : ℂ) = value z) :
    (range fun x => (A x,B x)).Finite := by
  classical
  obtain ⟨n,f,ind,contF,repr⟩ := finite_square_basis q cont E mem
  choose c hc using repr
  let b (x : X) : Fin 3 → ℂ := ![1, (A x : ℂ), (B x : ℂ)]
  let M (x : X) (ij : Fin n × Fin 3) := c x ij.1 * b x ij.2
  let S := {m | minorZero m ∧ ∀ z : Ioo u v,
    ∑ ij : Fin n × Fin 3, (f ij.1 z*affineColumns F ij.2 z)*m ij = value z}
  have finiteS : S.Finite := finite_function_product_arrays f (affineColumns F)
    (affine_columns_regular curv f ind contF) value
  have hm (x) : M x ∈ S := by
    refine ⟨fun i j k l => by dsimp [M]; ring, ?_⟩
    intro z
    rw [show (∑ ij : Fin n × Fin 3, _ * M x ij) = _ from
      outer_product_reading (fun i => f i z) (c x) (fun j => affineColumns F j z) (b x), hc]
    convert law x z using 2
    simp [b,affineColumns,Fin.sum_univ_succ,add_assoc]
  let col (m : Fin n × Fin 3 → ℂ) (j : Fin 3) := ∑ i, m (i,j)*f i p
  have hcol (x j) : col (M x) j = (q x p)^2*b x j := by
    rw [← hc, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; dsimp [M]; ring
  let decode (m : Fin n × Fin 3 → ℂ) := ((col m 1/col m 0).re,(col m 2/col m 0).re)
  apply (finiteS.image decode).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨M x,hm x,?_⟩
  have hn : q x p ^ 2 ≠ 0 := by intro h; exact hp (by simpa [h] using (law x p).symm)
  simp [decode,hcol,b,hn,mul_div_cancel_left₀]

/-- On a connected open parameter interval the preceding finite joint range
is a singleton whenever both shifts are continuous. Only one common nonzero
reading is needed, and analyticity of the profile is unnecessary. -/
theorem connected_affine_shifts {a b u v : ℝ} (F A B : ℝ → ℝ)
    (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0)
    (ca : ContinuousOn A (Ioo a b)) (cb : ContinuousOn B (Ioo a b))
    (q : Ioo a b → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x))
    (E : Submodule ℂ (Ioo u v → ℂ)) [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E)
    (value : Ioo u v → ℂ) (p : Ioo u v) (hp : value p ≠ 0)
    (law : ∀ x z, q x z ^ 2 * ((F z+A x+B x*z.val : ℝ) : ℂ) = value z) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, A x = A y ∧ B x = B y := by
  let f (x : ℝ) := (A x,B x)
  have finiteImage : (f '' Ioo a b).Finite := by
    rw [image_eq_range]
    exact finite_affine_shift_pairs F curv _ _ q cont E mem value p hp law
  have conn := isPreconnected_Ioo.image f (ca.prodMk cb)
  intro x hx y hy
  have eq : f x = f y := by
    classical
    by_cases different : f x = f y
    · exact different
    exfalso
    exact conn.infinite_of_nontrivial ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,different⟩ finiteImage
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

/-- Lemma F.S2 with the archived open rectangle, continuous branches,
nonvanishing denominators, curved analytic profile, and one shared finite
complex space of branches. Both real shifts are constant on the interval. -/
theorem finite_dimensional_affine_shifts (a b u v : ℝ) (_ : a<b) (huv : u<v)
    (F A B : ℝ → ℝ) (profile : ∀ z∈Ioo u v, AnalyticAt ℝ F z ∧ deriv (deriv F) z≠0)
    (ca : ContinuousOn A (Ioo a b)) (cb : ContinuousOn B (Ioo a b))
    (_ : ∀ x∈Ioo a b,∀ z∈Ioo u v,F z+A x+B x*z≠0)
    (q : Ioo a b → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x))
    (law : ∀ x z,(q x z)^2*((F z+A x+B x*z : ℝ) : ℂ)=1)
    (finite : ∃ E : Submodule ℂ (Ioo u v → ℂ),Module.Finite ℂ E ∧ ∀ x,q x∈E) :
    ∀ x∈Ioo a b,∀ y∈Ioo a b,A x=A y ∧ B x=B y := by
  obtain ⟨E,hE,mem⟩ := finite
  obtain ⟨z,hz⟩ := exists_between huv
  exact connected_affine_shifts F A B (fun t ht => (profile t ht).2) ca cb q cont E mem
    (fun _ => 1) ⟨z,hz⟩ one_ne_zero law

end
end Ericksen.OneTwist
