import Ericksen.NullUmbilicalGerm
import Ericksen.PhysicalUmbilicalFork
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- A specified physical middle-null development forces equality of the
actual principal shape rates on an entire material neighborhood. -/
theorem physical_null_chart_umbilical {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {Z : V → ℝ} {K : PartialHomeomorph V V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (ch : isMovingMiddlePoleChart L (fun i=>d i-d 1) F.base.coords Z K) :
    netShapeRate L 1 0 =ᶠ[𝓝 F.base.coords] netShapeRate L 1 2 := by
  let t:=fun i=>d i-d 1;let q:=K F.base.coords;let U:=nullPencilVariation L t K 2 2
  have ord:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have reg:=(physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  obtain ⟨w,k,P,Q,aw,ak,aP,aQ,_,normal⟩:=physical_null_transport_of_closed net reg ch
    (physical_developed_codazzi_rows pos inj lo hi net ch)
  have m : nullHeightReadings L t Z K w k q := normal.mono fun _ r=>⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩
  have rows:=physical_null_potential_curvature pos inj lo hi net ch aw ak m
  have distinct : -(t 0)⁻¹≠ -(t 2)⁻¹ := by
    intro e;exact inj.ne (show (0:Fin 3)≠2 by decide) (sub_left_inj.mp (inv_injective (neg_injective e)))
  obtain ⟨gap,spec⟩:=null_developed_spectral_rows ch distinct
  have positive : 0<q 1 := by dsimp only [q];rw [ch.1];exact Real.exp_pos _
  have un : ∀ᶠ y in 𝓝 q,U y≠0 := spec.mono fun _ r=>r.2.1
  have flat:=null_pure_hessians_vanish (U:=U) positive gap.ne' aw (null_vertical_variation_analytic ch reg)
    ak aP aQ un (by
      filter_upwards [normal,spec,rows] with y n s r
      exact ⟨n.2.2.2.2.2,by rw [n.1,n.2.2.1];exact s.2.2.2.2,r⟩)
  apply null_shape_umbilical ch
  filter_upwards [normal,flat] with y n z
  exact n.2.2.1.symm.trans z.2

/-- The physical lapse Hessian vanishes at the middle pole; once the
signed norm vanishes on a neighborhood, any nonzero first horizontal
lapse component there supplies a joint moving null chart at the mark. -/
theorem physical_chart_of_null_norm {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (live : netLapseForm L 1 0 F.base.coords≠0)
    (null : ∀ᶠ y in 𝓝 F.base.coords,netLapseNorm L (fun i=>d i-d 1) 1 0 2 y=0) :
    movingMiddlePoleChart L (fun i=>d i-d 1) F.base.coords := by
  have ord:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  apply moving_middle_null_chart (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
    (fun i ne=>sub_ne_zero.mpr (inj.ne ne)) _ null live
  filter_upwards [physical_net_pole_zero pos inj net] with y eq
  have gaps : (fun i=> -(1:ℝ)*d 1+1*d i)=(fun i=>d i-d 1) := by funext i;ring
  have a:=eq 1 0 2 (by decide) (by decide) (by decide) 1 one_ne_zero
  have b:=eq 1 2 0 (by decide) (by decide) (by decide) 1 one_ne_zero
  rw [gaps] at a b
  intro i j;fin_cases i <;> fin_cases j
  exact a.2.2.1
  exact a.2.2.2
  exact b.2.2.2
  exact b.2.2.1

/-- Nonnull points occur in every neighborhood of a fully coupled physical
mark. Only three nonzero directed bends are needed. No symmetry or velocity
is an input to this exclusion of persistent null lapse. -/
theorem physical_nonnull_lapse_frequent {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (bend₂₁ : netD L 2 (L 1) F.base.coords≠0)
    (bend₁₂ : netD L 1 (L 2) F.base.coords≠0) (bend₀₁ : netD L 0 (L 1) F.base.coords≠0) :
    ∃ᶠ y in 𝓝 F.base.coords,netLapseNorm L (fun i=>d i-d 1) 1 0 2 y≠0 := by
  intro e
  have zero:=e.mono fun _ h=>not_ne_iff.mp h
  have live : netLapseForm L 1 0 F.base.coords≠0 := by
    unfold netLapseForm;rw [net_lapse_first 0 1 ((net.2.2.2.self_of_nhds.1 1).differentiableAt (by decide))]
    exact mul_ne_zero (Real.exp_ne_zero _) bend₀₁
  obtain ⟨Z,K,c⟩:=physical_chart_of_null_norm pos inj lo hi net live zero
  rcases physical_umbilical_zero_bend pos inj net (physical_null_chart_umbilical pos inj lo hi net c) with h|h|h
  exact bend₂₁ h
  exact bend₁₂ h
  exact bend₀₁ h

/-- Every prescribed neighborhood of the marked point contains a nonempty
open subpatch with nonnull middle lapse, as used in the next tangency argument. -/
theorem physical_nonnull_lapse_subpatch {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (bend₂₁ : netD L 2 (L 1) F.base.coords≠0)
    (bend₁₂ : netD L 1 (L 2) F.base.coords≠0) (bend₀₁ : netD L 0 (L 1) F.base.coords≠0)
    {O : Set V} (near : O∈𝓝 F.base.coords) :
    ∃ S : Set V,IsOpen S ∧ S.Nonempty ∧ S⊆O ∧ ∀ y∈S,netLapseNorm L (fun i=>d i-d 1) 1 0 2 y≠0 := by
  have nz:=physical_nonnull_lapse_frequent pos inj lo hi net bend₂₁ bend₁₂ bend₀₁
  obtain ⟨T,sub,op,mem⟩:=mem_nhds_iff.mp near
  obtain ⟨y,nonzero,inside,data⟩:=(nz.and_eventually (Filter.Eventually.and (p:=fun z=>z∈T) (op.mem_nhds mem) net.2.2.2)).exists
  have ct : ContinuousAt (netLapseNorm L (fun i=>d i-d 1) 1 0 2) y :=
    (continuousAt_const.mul ((net_lapse_form_smooth data.1 1 0).continuousAt.pow 2)).add
      (continuousAt_const.mul ((net_lapse_form_smooth data.1 1 2).continuousAt.pow 2))
  obtain ⟨S,hS,os,ys⟩:=mem_nhds_iff.mp (Filter.Eventually.and (p:=fun z=>z∈T) (op.mem_nhds inside) (ct.eventually_ne nonzero))
  exact ⟨S,os,⟨y,ys⟩,fun z hz=>sub (hS hz).1,fun z hz=>(hS hz).2⟩

/-- The fully coupled physical germ with all three positive signed speeds
is impossible at either normalized common-similarity rate. The transverse
continuation forces a null neighborhood, contradicted by the physical
nonnull points of the same germ. -/
theorem physical_positive_speed_exclusion {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    False := by
  have near:=physical_similarity_null_neighborhood rate pos inj lo hi net law initial coupled
  have nz:=physical_nonnull_lapse_frequent pos inj lo hi net (coupled 2 1 (by decide))
    (coupled 1 2 (by decide)) (coupled 0 1 (by decide))
  exact nz (near.mono fun _ h ne=>ne h.1)

end
end Ericksen.OneTwist
