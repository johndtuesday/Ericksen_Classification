import Ericksen.PhysicalPoleCurvature
import Ericksen.KillingTransversePatch
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Constant rescaling of a common generator scales its common rate by
the same factor, with both actual metric Lie equations retained. -/
theorem net_common_rate_scale {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (law : netCommonRate L w X γ y) (c : ℝ) : netCommonRate L w (fun x=>c • X x) (c*γ) y := by
  refine ⟨law.1.const_smul c,?_⟩
  intro t ht u v
  have left (s : V) : netMetric L t y (c • s) v=c*netMetric L t y s v := by
    unfold netMetric;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;simp only [Pi.smul_apply,smul_eq_mul];ring
  have right (s : V) : netMetric L t y u (c • s)=c*netMetric L t y u s := by
    unfold netMetric;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;simp only [Pi.smul_apply,smul_eq_mul];ring
  dsimp only
  rw [fderiv_const_smul law.1,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,left,right]
  change c*_+c*_+c*_=_
  linear_combination c*law.2 t ht u v

/-- Every common similarity on the ordered fully coupled physical germ
has simultaneous transversality on a relatively dense open set. Only
rate zero requires nonvanishing of the field at the original mark. -/
theorem physical_similarity_transverse_patch {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (live : γ=0 → X F.base.coords≠0) (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) :
    ∃ O S : Set V,IsOpen O ∧ F.base.coords∈O ∧ IsOpen S ∧ S⊆O ∧ O⊆closure S ∧
      ∀ y∈O,(y∈S ↔ ∀ i,X y i≠0) := by
  by_cases zero : γ=0
  · subst γ;exact physical_killing_transverse_patch pos inj lo hi net law (live rfl) coupled
  have scaled:=law.mono fun y h=>net_common_rate_scale h γ⁻¹
  rw [inv_mul_cancel₀ zero] at scaled
  have affine:=physical_common_field_affine inj net law
  apply affine_transversality_patch _ _ X affine
  intro k
  by_contra! dead
  apply physical_proper_tangency_exclusion pos inj lo hi net scaled coupled k
  filter_upwards [affine] with y h
  simp [Pi.smul_apply,h k,dead]

/-- There are arbitrarily close marks with a whole open neighborhood
where the middle lapse is nonnull and all three components are nonzero,
simultaneously, for every admissible common rate. -/
theorem physical_simultaneous_nonnull_transverse {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (live : γ=0 → X F.base.coords≠0) (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) :
    ∃ᶠ p in 𝓝 F.base.coords,∀ᶠ y in 𝓝 p,(∀ i,X y i≠0) ∧ netLapseNorm L (fun k=>d k-d 1) 1 0 2 y≠0 := by
  let N:=netLapseNorm L (fun k=>d k-d 1) 1 0 2
  obtain ⟨O,S,op,mark,os,sub,dense,char⟩:=physical_similarity_transverse_patch pos inj lo hi net law live coupled
  have nonnull:=physical_proper_nonnull_frequent (n:=1) (i:=0) (j:=2) pos inj lo hi net coupled (by decide) (by decide) (by decide)
  intro bad
  obtain ⟨p,nz,hp,reg,avoid⟩:=(nonnull.and_eventually ((show ∀ᶠ x in 𝓝 F.base.coords,x∈O from op.mem_nhds mark).and
    (net.2.2.2.and bad.eventually_nhds))).exists
  have cont : ContinuousAt N p:=(continuousAt_const.mul ((net_lapse_form_smooth reg.1 1 0).continuousAt.pow 2)).add
    (continuousAt_const.mul ((net_lapse_form_smooth reg.1 1 2).continuousAt.pow 2))
  have near:=cont.eventually_ne nz
  obtain ⟨q,hq,safe,fail⟩:=((mem_closure_iff_frequently.mp (dense hp)).and_eventually (near.eventually_nhds.and avoid)).exists
  apply fail
  filter_upwards [os.mem_nhds hq,safe] with y hy hn
  exact ⟨(char y (sub hy)).mp hy,hn⟩
end
end Ericksen.OneTwist
