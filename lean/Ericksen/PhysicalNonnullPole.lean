import Ericksen.CenteredPoleDevelopment
import Ericksen.PhysicalNullLapseExclusion
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The complementary poles have same-sign nonzero gaps at either
extremal principal label in the ordered physical spectrum. -/
theorem proper_extreme_gap_sign {d : V} (lo : d 2<d 1) (hi : d 1<d 0) {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (extreme : n≠1) :
    (0<d i-d n ∧ 0<d j-d n) ∨ (d i-d n<0 ∧ d j-d n<0) := by
  have gap := lo.trans hi
  fin_cases n <;> fin_cases i <;> fin_cases j <;> simp_all [sub_pos,sub_neg]

/-- For any ordered choice of the two complementary axes, a nonnull
lapse is attained arbitrarily near the fully coupled mark. The middle label
uses the exclusion of a persistently null covector. -/
theorem physical_proper_nonnull_frequent {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0)
    {n i j : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j) :
    ∃ᶠ p in 𝓝 F.base.coords,netLapseNorm L (fun k=>d k-d n) n i j p≠0 := by
  by_cases mid : n=1
  · subst n
    have row:=physical_nonnull_lapse_frequent pos inj lo hi net (coupled 2 1 (by decide))
      (coupled 1 2 (by decide)) (coupled 0 1 (by decide))
    have eq : netLapseNorm L (fun k=>d k-d 1) 1 i j=netLapseNorm L (fun k=>d k-d 1) 1 0 2 := by
      funext y;fin_cases i <;> fin_cases j <;> simp_all [netLapseNorm,add_comm]
    rwa [eq]
  · have ne:=(net_coupled_pole_regular (fun k=>(net.2.2.2.self_of_nhds.1 k).differentiableAt (by decide)) coupled ni nj).1
    change netLapseForm L n i F.base.coords≠0 at ne
    have nz : netLapseNorm L (fun k=>d k-d n) n i j F.base.coords≠0 := by
      unfold netLapseNorm
      rcases proper_extreme_gap_sign lo hi ij ni nj mid with h|h
      · exact (add_pos_of_pos_of_nonneg (mul_pos h.1 (sq_pos_of_ne_zero ne)) (mul_nonneg h.2.le (sq_nonneg _))).ne'
      · exact (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h.1 (sq_pos_of_ne_zero ne)) (mul_nonpos_of_nonpos_of_nonneg h.2.le (sq_nonneg _))).ne
    exact fun h=>nz (not_ne_iff.mp h.self_of_nhds)

/-- Physical measurements retained on the chosen open germ after moving
to a nonnull point. The Gauss row is supplied for the whole nearby pencil,
before differentiating in the pencil parameter. -/
def properPhysicalPoleRows (d : V) (L : Fin 3 → V → ℝ) (X : V → V) (n i j : Fin 3) (p : V) : Prop :=
  (∀ k,AnalyticAt ℝ (L k) p) ∧ AnalyticAt ℝ X p ∧
  ∀ᶠ y in 𝓝 p,(∑ k,L k y)=0 ∧ X y n=0 ∧ pd n X y=0 ∧
    (∀ k m,k≠m → netD L k (L m) y≠0) ∧
    (∀ k,along X (netLapseForm L n k) y=0 ∧ along X (netShapeRate L n k) y=netShapeRate L n k y) ∧
    (∀ k,k≠n → netLeafCodazziRate L (fun m=>d m-d n) n i j k y=
      netLeafCodazziRate L (fun m=>d m-d n) n j i k y) ∧
    ∀ ε : ℝ,(∀ k,k≠n → d k-d n+ε≠0) →
      netLeafGauss (fun k=>d k-d n+ε) (netBends L y) (fun u m=>netD L u (fun z=>netBends L z m) y) n i j =
        ε*netShapeRate L n i y*netShapeRate L n j y

/-- For any prescribed pole the original proper-tangency germ supplies
a centered analytic chart and the physical Gauss, Codazzi, volume, transport,
and nondegeneracy readings arbitrarily close to the original mark. -/
theorem physical_centered_pole_frequent {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) :
    ∃ᶠ p in 𝓝 F.base.coords,properPhysicalPoleRows d L X n i j p ∧
      ∃ e f g h T K,centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K := by
  let t:=fun k=>d k-d n
  have nz (k) (kn : k≠n) : t k≠0 := sub_ne_zero.mpr (inj.ne kn)
  have ord:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have regs:=(physical_net_chart_analytic pos inj net ord).mono fun _ h=>h.1
  have ax:=proper_field_analytic inj net law
  have full : ∀ᶠ y in 𝓝 F.base.coords,∀ k m,k≠m → netD L k (L m) y≠0 := by
    apply eventually_all.mpr;intro k;apply eventually_all.mpr;intro m;by_cases eq : k=m
    · exact Filter.Eventually.of_forall fun _ ne=>False.elim (ne eq)
    have an : AnalyticAt ℝ (netD L k (L m)) F.base.coords := by
      simp_rw [funext (netD_eq L k (L m))]
      exact (regs.self_of_nhds k).neg.rexp'.mul (null_partial_analytic (regs.self_of_nhds m) k)
    exact (an.continuousAt.eventually_ne (coupled k m eq)).mono fun _ ne _=>ne
  have tr:=physical_leaf_tangent_transport n inj net law tangent
  have fix:=proper_lapse_form_invariant inj net law tangent
  have zero:=physical_net_pole_zero pos inj net
  have gap : (fun m=> -(1:ℝ)*d n+1*d m)=t := by funext m;dsimp [t];ring
  have parallel : ∀ᶠ y in 𝓝 F.base.coords,netPoleHessianZero L t n i j y := by
    filter_upwards [zero] with y eq
    have a:=eq n i j ij ni nj 1 one_ne_zero
    have b:=eq n j i ij.symm nj ni 1 one_ne_zero
    rw [gap] at a b
    intro k m;fin_cases k <;> fin_cases m
    exact a.2.2.1
    exact a.2.2.2
    exact b.2.2.2
    exact b.2.2.1
  have physical : ∀ᶠ p in 𝓝 F.base.coords,properPhysicalPoleRows d L X n i j p := by
    filter_upwards [regs,ax.eventually_analyticAt,eventually_eventually_nhds.mpr
      (net.2.2.2.and (tangent.and (tr.and (full.and (fix.and ((physical_similarity_work_invariant inj net law).and
        (zero.and (physical_net_pole_equations pos net))))))))] with p ap xp near
    refine ⟨ap,xp,?_⟩
    filter_upwards [near] with y data
    obtain ⟨obs,yn,transport,bends,fr,inv,pole,pencil⟩:=data
    have pc:=pole n i j ij ni nj 1 one_ne_zero
    rw [gap] at pc
    refine ⟨obs.2.1,yn,transport.1,bends,fun k=>⟨fr k,by simpa only [netShapeRate,one_mul] using (inv n k).1⟩,pc.2.1,?_⟩
    intro ε regular
    have g : (fun m=>(ε-d n)+1*d m)=(fun m=>d m-d n+ε) := by funext m;ring
    have a:=pencil n i j ij ni nj (ε-d n) 1
    rw [g] at a
    simpa only [sub_self,zero_add] using (a regular).1
  have frequent:=physical_proper_nonnull_frequent pos inj lo hi net coupled ij ni nj
  apply (frequent.and_eventually (physical.and (eventually_eventually_nhds.mpr
    (law.and (tangent.and (tr.and (fix.and parallel))))))).mono
  rintro p ⟨nonnull,phys,near⟩
  refine ⟨phys,centered_pole_development ij ni nj nz (inv_injective.comp inj) phys.1 phys.2.1
    (near.mono fun _ h=>h.1) (near.mono fun _ h=>h.2.1) (near.mono fun _ h=>by simpa using h.2.2.1.2.2)
    (near.mono fun _ h=>h.2.2.2.1) (near.mono fun _ h=>h.2.2.2.2) nonnull⟩
end
end Ericksen.OneTwist
