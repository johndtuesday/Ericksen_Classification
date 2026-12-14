import Ericksen.SignedPrincipalSimilarity
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- Exclude transverse physical fields at either normalized rate from
signed nonzero components at the mark and all six nonzero bends. The
positive-speed proof already contains the middle-lapse alternative. -/
theorem physical_signed_transverse_normalized {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1)
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun k=>(d k)⁻¹) X γ y)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) (trans : ∀ i,X F.base.coords i≠0) : False := by
  obtain ⟨s,speeds⟩:=net_sign_positive_speeds L X F.base.coords trans
  apply physical_positive_speed_exclusion rate pos inj lo hi (physical_principal_net_sign s net) _ speeds
  · intro i j ne
    rw [net_sign_frame_reading]
    change netSign s i*netD L i (L j) (netSignEquiv s (netSignEquiv s F.base.coords))≠0
    rw [net_sign_invol]
    exact mul_ne_zero (left_ne_zero_of_mul ((net_sign_unit s i).trans_ne one_ne_zero)) (coupled i j ne)
  · exact ((net_sign_tendsto s F.base.coords).eventually law).mono fun _ h=>net_sign_common_rate s h

/-- The signed physical transverse exclusion at arbitrary common rate
and fixed positive ordered simple spectrum. -/
theorem physical_signed_transverse_exclusion {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun k=>(d k)⁻¹) X γ y)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) (trans : ∀ i,X F.base.coords i≠0) : False := by
  by_cases zero : γ=0
  · exact physical_signed_transverse_normalized (Or.inl zero) pos inj lo hi net law coupled trans
  have scaled:=law.mono fun y h=>net_common_rate_scale h γ⁻¹
  rw [inv_mul_cancel₀ zero] at scaled
  exact physical_signed_transverse_normalized (Or.inr rfl) pos inj lo hi net scaled coupled
    (fun k=>mul_ne_zero (inv_ne_zero zero) (trans k))

/-- Full coupling persists on a physical principal net near its mark. -/
theorem physical_full_coupling_near {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j,i≠j → netD L i (L j) y≠0 := by
  have reg:=net.2.2.2.self_of_nhds.1
  apply eventually_all.mpr;intro i;apply eventually_all.mpr;intro j;by_cases ne : i=j
  · exact .of_forall fun _ h=>(h ne).elim
  have ct : ContinuousAt (netD L i (L j)) F.base.coords := by
    rw [funext (netD_eq L i (L j))];exact (reg i).continuousAt.neg.rexp.mul (pd_smooth (reg j) i).continuousAt
  exact (ct.eventually_ne (coupled i j ne)).mono fun _ h _=>h

/-- On the fully coupled physical germ every proper homothety and every
Killing generator nonzero at the mark is impossible, including those
having zero principal components at the mark. -/
theorem physical_active_similarity_exclusion {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun k=>(d k)⁻¹) X γ y)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) (live : γ=0 → X F.base.coords≠0) : False := by
  have trans:=physical_simultaneous_nonnull_transverse pos inj lo hi net law live coupled
  obtain ⟨p,patch,reb,localLaw,bends⟩:=(trans.and_eventually ((physical_principal_net_rebase net).and
    (law.eventually_nhds.and (physical_full_coupling_near net coupled)))).exists
  obtain ⟨hF,hJ,g,_,localNet⟩:=reb
  exact physical_signed_transverse_exclusion pos inj lo hi localNet localLaw bends patch.self_of_nhds.1

/-- The only common similarity germ is the zero field of rate zero.
Rebasing excludes Killing fields vanishing just at the original mark. -/
theorem physical_fully_coupled_similarity_iff {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} (X : V → V) (γ : ℝ) (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    (∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun k=>(d k)⁻¹) X γ y) ↔ γ=0 ∧ X =ᶠ[𝓝 F.base.coords] 0 := by
  constructor
  · intro law
    have rate : γ=0 := by by_contra hn;exact physical_active_similarity_exclusion pos inj lo hi net law coupled (fun hz=>(hn hz).elim)
    refine ⟨rate,?_⟩
    filter_upwards [physical_principal_net_rebase net,law.eventually_nhds,physical_full_coupling_near net coupled] with y reb ly bends
    obtain ⟨hF,hJ,g,_,localNet⟩:=reb
    by_contra hn
    exact physical_active_similarity_exclusion pos inj lo hi localNet ly bends (fun _=>hn)
  · rintro ⟨rfl,zero⟩
    filter_upwards [zero.eventually_nhds] with y hy
    have df : HasFDerivAt (𝕜:=ℝ) X 0 y := (hasFDerivAt_const (𝕜:=ℝ) (0:V) y).congr_of_eventuallyEq hy
    refine ⟨df.differentiableAt,?_⟩
    intro t _ u v
    rw [show X y=0 from hy.self_of_nhds,df.fderiv]
    simp [netMetric]
end
end Ericksen.OneTwist
