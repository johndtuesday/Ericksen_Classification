import Ericksen.SmallRealTangent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- Finite generators cut out the same tangent as the full vanishing
ideal. Their readings assemble into a real C¹ defining map. -/
theorem finite_tangent_readings (K : Set (AugmentedIndex → ℝ)) :
    ∃ (n : ℕ) (G : (AugmentedIndex → ℝ) → Fin n → ℝ),ContDiff ℝ 1 G ∧
      (∀ x∈K,G x=0) ∧ ∀ x∈K,LinearMap.ker (fderiv ℝ G x).toLinearMap=realAlgebraicTangent K x := by
  obtain ⟨n,g,gen⟩:=Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp inferInstance (vanishingIdeal K))
  change Ideal.span (range g)=vanishingIdeal K at gen
  let G:=fun (x : AugmentedIndex → ℝ) i=>eval x (g i)
  have mem (i) : g i∈vanishingIdeal K := gen ▸ Ideal.subset_span ⟨i,rfl⟩
  refine ⟨n,G,contDiff_pi.mpr (fun i=>state_polynomial_smooth (g i)),fun x hx=>funext (fun i=>mem i x hx),?_⟩
  intro x hx
  have coord (v : AugmentedIndex → ℝ) (i) : fderiv ℝ G x v i=directionValue x v (g i) := by
    rw [direction_value_fderiv,fderiv_pi fun i=>(state_polynomial_smooth (g i)).differentiable (by norm_num) x]
    rfl
  ext v; constructor
  · intro hv
    change fderiv ℝ G x v=0 at hv
    have kill (i) : directionValue x v (g i)=0 := (coord v i).symm.trans (congrFun hv i)
    apply (Submodule.mem_iInf _).mpr; rintro ⟨p,hp⟩
    change fderiv ℝ (fun y=>eval y p) x v=0
    rw [←direction_value_fderiv]
    rw [←gen] at hp
    obtain ⟨c,rfl⟩:=Ideal.mem_span_range_iff_exists_fun.mp hp
    simpa [directionValue,map_sum,Derivation.leibniz,smul_eq_mul,mem _ x hx] using
      (show ∑ i,eval x (c i)*directionValue x v (g i)=0 by simp [kill])
  · intro hv
    change fderiv ℝ G x v=0
    funext i
    rw [coord,direction_value_fderiv]
    exact (Submodule.mem_iInf _).mp hv ⟨g i,mem i⟩

/-- An injective strict derivative in finite dimensions makes the map
injective on an ambient neighborhood of the marked point. -/
theorem strict_immersion_inj_on {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {x : E} {D : E →L[ℝ] F}
    (hd : HasStrictFDerivAt f D x) (inj : Function.Injective D) :
    ∃ U∈𝓝 x,InjOn f U := by
  obtain ⟨L,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A:=L.toContinuousLinearMap
  have eq : A.comp D=(ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    ext v; exact LinearMap.congr_fun left v
  have h:=(A.hasStrictFDerivAt.comp x hd)
  rw [eq] at h
  let e:=h.toPartialHomeomorph (A ∘ f)
  exact ⟨e.source,e.open_source.mem_nhds h.mem_toPartialHomeomorph_source,fun _ hx _ hy hxy=>
    e.injOn hx hy (congrArg A hxy)⟩

/-- A rank-two patch fills a relative neighborhood in K when the real
algebraic tangent at its base has dimension at most two. The patch lies
in K only locally; any parameter neighborhood may be prescribed. -/
theorem surface_chart_relative_neighborhood (K : Set (AugmentedIndex → ℝ))
    (F : (Fin 2 → ℝ) → AugmentedIndex → ℝ) (a : Fin 2 → ℝ)
    (D : (Fin 2 → ℝ) →L[ℝ] (AugmentedIndex → ℝ)) (hd : HasStrictFDerivAt F D a)
    (inj : Function.Injective D) (inside : ∀ᶠ t in 𝓝 a,F t∈K)
    (dim : Module.finrank ℝ (realAlgebraicTangent K (F a))≤2) (W : Set (Fin 2 → ℝ)) (hw : W∈𝓝 a) :
    F '' W∈𝓝[K] (F a) := by
  let x:=F a
  obtain ⟨n,G,smooth,vanish,tangent⟩:=finite_tangent_readings K
  let B:=fderiv ℝ G x
  have reg:=smooth.contDiffAt.hasStrictFDerivAt (x:=x) (by norm_num)
  have zero : (G ∘ F)=ᶠ[𝓝 a] (fun _=>0) := inside.mono fun t ht=>vanish _ ht
  have chain:=reg.comp a hd
  have zcomp : B.comp D=0 := chain.hasFDerivAt.unique
    ((hasFDerivAt_const (0:Fin n → ℝ) a).congr_of_eventuallyEq zero)
  have sub : LinearMap.range D.toLinearMap≤LinearMap.ker B.toLinearMap := by
    rintro _ ⟨v,rfl⟩; exact DFunLike.congr_fun zcomp v
  have rank : Module.finrank ℝ (LinearMap.range D.toLinearMap)=2 := by
    simpa using LinearMap.finrank_range_of_inj (f:=D.toLinearMap) inj
  have eqker:=Submodule.eq_of_le_of_finrank_le sub (by rwa [rank,tangent x inside.self_of_nhds])
  obtain ⟨L,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A:=L.toContinuousLinearMap
  have retraction (v : Fin 2 → ℝ) : A (D v)=v := LinearMap.congr_fun left v
  let H:=fun y=>(A y,G y)
  have hh : HasStrictFDerivAt H (A.prod B) x := A.hasStrictFDerivAt.prodMk reg
  have full : Function.Injective (A.prod B) := by
    apply (LinearMap.ker_eq_bot (f:=(A.prod B).toLinearMap)).mp
    apply le_antisymm _ bot_le
    intro u hu
    change (A u,B u)=(0,0) at hu
    have inKer : u∈LinearMap.ker B.toLinearMap := congrArg Prod.snd hu
    rw [←eqker] at inKer
    obtain ⟨v,rfl⟩:=inKer
    have zv : v=0 := (retraction v).symm.trans (congrArg Prod.fst hu)
    simp [zv]
  obtain ⟨U,un,unique⟩:=strict_immersion_inj_on hh full
  have surj : Function.Surjective (A.comp D) := fun z=>⟨z,retraction z⟩
  have openMap:=(A.hasStrictFDerivAt.comp a hd).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  have patch : (A ∘ F) '' (W ∩ F ⁻¹' U ∩ F ⁻¹' K)∈𝓝 (A x) := by
    change _∈𝓝 (A (F a))
    rw [←openMap]
    exact image_mem_map (inter_mem (inter_mem hw (hd.continuousAt un)) inside)
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨U ∩ A ⁻¹' ((A ∘ F) '' (W ∩ F ⁻¹' U ∩ F ⁻¹' K)),inter_mem un (A.continuous.continuousAt patch),?_⟩
  rintro y ⟨⟨uy,t,⟨⟨tw,ut⟩,kt⟩,reading⟩,ky⟩
  exact ⟨t,tw,unique ut uy (Prod.ext reading ((vanish _ kt).trans (vanish _ ky).symm))⟩

end
end Ericksen.Plane
