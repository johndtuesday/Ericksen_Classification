import Ericksen.PhysicalKillingExclusion
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame
noncomputable section

/-- Failure of uniform ratios on a compact normalized closure gives a
specific limiting ray with a zero speed component. -/
theorem nonuniform_speed_boundary (S : ℝ × ℝ → Vec 6 × V) (positive : ∀ p i,0<(S p).2 i)
    (compact : IsCompact (closure (range (fun p=>workRayPoint (S p)))))
    (fail : ¬∃ ε>0,∀ p i j,ε≤(S p).2 i/(S p).2 j) :
    ∃ z∈closure (range (fun p=>workRayPoint (S p))),∃ i,z.2 i=0 := by
  let K:=closure (range (fun p=>workRayPoint (S p)))
  by_contra! nobound
  have ne : K.Nonempty:=⟨_,subset_closure (mem_range_self (0:ℝ×ℝ))⟩
  have each (i : Fin 3) : ∃ a>0,∀ z∈K,a≤z.2 i:=by
    have ct : Continuous (fun z : Vec 6 × V=>z.2 i):=(continuous_apply i).comp continuous_snd
    obtain ⟨z,hz,h⟩:=compact.exists_isMinOn ne ct.continuousOn
    exact ⟨z.2 i,lt_of_le_of_ne ((work_boundary_simplex S positive hz).2 i) (nobound z hz i).symm,fun w hw=>h hw⟩
  choose a ha low using each
  obtain ⟨k,_,least⟩:=Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  apply fail
  exact ⟨a k,ha k,fun p i j=>(normalized_speed_ratio (ha k) (S p) (positive p)
    (fun i=>(least i (Finset.mem_univ i)).trans (low i _ (subset_closure (mem_range_self p)))) i j).1⟩

/-- At either normalized rate, one nonzero marked work forces an actual
boundary ray in the projective closure of the physical work plane. -/
theorem physical_similarity_boundary {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) {i j : Fin 3} (ne : i≠j)
    (work : netSimilarityWork L X i j F.base.coords≠0) :
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
    ∃ z∈closure (range (fun p=>workRayPoint (S p))),∃ i,z.2 i=0 := by
  have positive:=physical_work_plane_positive pos inj net law initial
  exact nonuniform_speed_boundary _ positive (work_plane_ray_closure_compact pos inj γ _ positive)
    (physical_similarity_ratios_impossible rate pos inj net law initial ne work)

/-- The conclusion at the original fully coupled mark for both normalized
rates: zero middle work charge, zero Lorentz norm, and two nonzero transverse
lapse readings. The boundary point is now derived from the germ. -/
theorem physical_similarity_null_lapse {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let o:=F.base.coords
    netWorkCharges (netWorkLambda d) (netOrderedWorks L X o) 1=0 ∧
    netLapseNorm L (fun i=>d i-d 1) 1 0 2 o=0 ∧ netLapseForm L 1 0 o≠0 ∧ netLapseForm L 1 2 o≠0 := by
  obtain ⟨z,hz,i,zero⟩:=physical_similarity_boundary rate pos inj net law initial (i:=0) (j:=1)
    (by decide) (mul_ne_zero (coupled 0 1 (by decide)) (initial 1).ne')
  exact physical_boundary_null_lapse pos inj lo hi net law initial coupled hz ⟨i,zero⟩
end
end Ericksen.OneTwist
