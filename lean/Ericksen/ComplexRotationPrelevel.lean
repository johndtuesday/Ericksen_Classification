import Ericksen.AngularLocus

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- The actual three determining columns evaluated at a complex state. -/
def complexKillingColumns (d : V) (S : Fin 17 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 17 → ℂ) where
  toFun v j:=∑ i,v i*eval₂ Complex.ofRealHom S (circuit d (geometricRhs d) i j)
  map_add' v w:=by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a v:=by ext j; simp [mul_assoc,Finset.mul_sum]

/-- At real states the complex determining map applies the measured real
map independently to the real and imaginary parts of the velocity. -/
theorem complex_columns_parts (d : V) (S : Vec 17) (v : Fin 3 → ℂ) (j : Fin 17) :
    ((complexKillingColumns d (fun n=>(S n : ℂ)) v) j).re=killingColumns d S (fun i=>(v i).re) j ∧
    ((complexKillingColumns d (fun n=>(S n : ℂ)) v) j).im=killingColumns d S (fun i=>(v i).im) j := by
  have real (p : Poly 17) : eval₂ Complex.ofRealHom (fun n=>(S n : ℂ)) p=(eval S p : ℂ) :=
    (eval₂_comp Complex.ofRealHom S p).symm
  have last (x : V) : (Fin.snoc x 0 : Fin 4 → ℝ) 3=0 := by change (Fin.snoc x 0 : Fin 4 → ℝ) (Fin.last 3)=0; rw [Fin.snoc_last]
  simp [complexKillingColumns,killingColumns,motionColumns,real,Complex.mul_re,Complex.mul_im,last]

/-- A prescribed real kernel line at a realized state complexifies to exactly
that complex line, and the complex determining map has rank two. -/
theorem complex_kernel_of_real_line (d : V) (S : Vec 17) (u : V) (nz : u≠0)
    (line : LinearMap.ker (killingColumns d S)=Submodule.span ℝ {u}) :
    let B:=complexKillingColumns d (fun i=>(S i : ℂ))
    let U:=fun i=>(u i : ℂ)
    LinearMap.ker B=Submodule.span ℂ {U} ∧ Module.finrank ℂ (LinearMap.range B)=2 := by
  let B:=complexKillingColumns d (fun i=>(S i : ℂ))
  let U:=fun i=>(u i : ℂ)
  have ker : killingColumns d S u=0 := by
    change u∈LinearMap.ker _; rw [line]; exact Submodule.subset_span (Set.mem_singleton u)
  have clear : B U=0 := by
    funext j
    apply Complex.ext
    · simpa only [U,Complex.ofReal_re,ker,Pi.zero_apply,Complex.zero_re] using (complex_columns_parts d S U j).1
    · simpa only [U,Complex.ofReal_im,show (fun _ : Fin 3=>(0:ℝ))=(0:V) from rfl,map_zero,Pi.zero_apply,Complex.zero_im] using (complex_columns_parts d S U j).2
  have cl : LinearMap.ker B=Submodule.span ℂ {U} := by
    apply le_antisymm
    · intro w hw
      change B w=0 at hw
      have re : (fun i=>(w i).re)∈LinearMap.ker (killingColumns d S) := by
        change killingColumns d S _=0; funext j; rw [←(complex_columns_parts d S w j).1,show complexKillingColumns d (fun i=>(S i : ℂ)) w=0 from hw]; rfl
      have im : (fun i=>(w i).im)∈LinearMap.ker (killingColumns d S) := by
        change killingColumns d S _=0; funext j; rw [←(complex_columns_parts d S w j).2,show complexKillingColumns d (fun i=>(S i : ℂ)) w=0 from hw]; rfl
      rw [line] at re im
      obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp re
      obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp im
      apply Submodule.mem_span_singleton.mpr
      refine ⟨⟨a,b⟩,?_⟩
      funext i; apply Complex.ext
      · simpa [U,Complex.mul_re] using congrFun ha i
      · simpa [U,Complex.mul_im] using congrFun hb i
    · apply Submodule.span_le.mpr; rintro _ (rfl : _=U); exact clear
  have nonzero : U≠0 := by
    intro eq; apply nz; funext i; exact congrArg Complex.re (congrFun eq i)
  have dim:=B.finrank_range_add_finrank_ker
  rw [cl,finrank_span_singleton nonzero] at dim
  have total : Module.finrank ℂ (Fin 3 → ℂ)=3 := by simp
  exact ⟨cl,by change Module.finrank ℂ (LinearMap.range B)=2; omega⟩

/-- The pre-level set from §H.7.2. It retains the complex compatible
state, the rank-two condition, the prescribed nonzero length when supplied,
and the three components of the normalized generator. -/
def rankTwoPrelevel (d : V) (G : ℂ) : Set (AugmentedIndex → ℂ) := {x |
  let S:=x ∘ Sum.inl
  let u:=x ∘ Sum.inr
  let B:=complexKillingColumns d S
  S∈MvPolynomial.zeroLocus (paperIdeal d) ∧ Module.finrank ℂ (LinearMap.range B)=2 ∧ B u=0 ∧ ∑ i,(u i)^2=G}

/-- The exact pre-level projection has at most the two sign lifts in
each fiber at nonzero length, using the paper's polynomial matrix. -/
theorem prelevel_fiber_sign (d : V) (G : ℂ) (nz : G≠0) (x y : AugmentedIndex → ℂ)
    (hx : x∈rankTwoPrelevel d G) (hy : y∈rankTwoPrelevel d G) (same : x ∘ Sum.inl=y ∘ Sum.inl) :
    y ∘ Sum.inr=x ∘ Sum.inr ∨ y ∘ Sum.inr= -(x ∘ Sum.inr) := by
  let B:=complexKillingColumns d (x ∘ Sum.inl)
  apply rank_two_speed_fiber B hx.2.1 hx.2.2.1 _ nz hx.2.2.2 hy.2.2.2
  simpa only [B,same] using hy.2.2.1

end
end Ericksen.Plane
