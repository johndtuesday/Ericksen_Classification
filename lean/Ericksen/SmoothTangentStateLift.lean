import Ericksen.NetScalingTangency
import Ericksen.RelatedFieldBracket
import Ericksen.RealStateSection
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A smooth immersion admits a smooth local left inverse in the ambient
state space, obtained by a fixed linear projection and the inverse function theorem. -/
theorem net_state_local_retraction {S : V → Fin 9 → ℝ} {p : V} (smooth : ContDiffAt ℝ ∞ S p)
    (rank : Function.Injective (fderiv ℝ S p)) :
    ∃ Q : (Fin 9 → ℝ) → V,ContDiffAt ℝ ∞ Q (S p) ∧ Q ∘ S =ᶠ[𝓝 p] id := by
  let D:=fderiv ℝ S p
  obtain ⟨proj,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr rank)
  let A:=proj.toContinuousLinearMap
  let G:=A ∘ S
  have reg : ContDiffAt ℝ ∞ G p:=A.contDiff.contDiffAt.comp p smooth
  let e:=ContinuousLinearEquiv.refl ℝ V
  have comp : A.comp D=e.toContinuousLinearMap:=ContinuousLinearMap.ext fun v=>LinearMap.congr_fun left v
  have hd : HasFDerivAt G e.toContinuousLinearMap p:=comp ▸ (A.hasFDerivAt.comp p (smooth.differentiableAt (by simp)).hasFDerivAt)
  have one : (1:WithTop ℕ∞)≤∞:=by simp
  let q:=reg.localInverse hd one
  have hq : ContDiffAt ℝ ∞ q (A (S p)):=reg.to_localInverse hd one
  refine ⟨q ∘ A,hq.comp (S p) A.contDiff.contDiffAt,?_⟩
  exact (reg.hasStrictFDerivAt' hd one).eventually_left_inverse

/-- A smooth tangent field on state space pulls back to a smooth field
on the original rank-three germ. The image condition is required only
where the state derivative is injective. -/
theorem net_state_tangent_lift {S : V → Fin 9 → ℝ} {H : (Fin 9 → ℝ) → Fin 9 → ℝ} {p : V}
    (reg : ContDiffAt ℝ ∞ S p) (smoothH : ContDiffAt ℝ ∞ H (S p)) (rank : Function.Injective (fderiv ℝ S p))
    (tangent : ∀ᶠ y in 𝓝 p,Function.Injective (fderiv ℝ S y) → ∃ w,fderiv ℝ S y w=H (S y)) :
    ∃ X : V → V,ContDiffAt ℝ ∞ X p ∧ ∀ᶠ y in 𝓝 p,Function.Injective (fderiv ℝ S y) ∧ fderiv ℝ S y (X y)=H (S y) := by
  obtain ⟨Q,sq,left⟩:=net_state_local_retraction reg rank
  let X:=fun y=>fderiv ℝ Q (S y) (H (S y))
  refine ⟨X,((sq.fderiv_right (m:=∞) (by simp)).comp p reg).clm_apply (smoothH.comp p reg),?_⟩
  have sr : ContDiffAt ℝ 1 S p:=reg.of_le (by decide)
  have qr : ContDiffAt ℝ 1 Q (S p):=sq.of_le (by decide)
  filter_upwards [sr.eventually (by decide),reg.continuousAt.tendsto.eventually (qr.eventually (by decide)),
    left.eventually_nhds,tangent] with y sy qy inverse tan
  have eq : Q ∘ S =ᶠ[𝓝 y] id:=inverse
  have jet:=eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp y (qy.differentiableAt (by simp)) (sy.differentiableAt (by simp)),fderiv_id] at jet
  have undo (w : V) : fderiv ℝ Q (S y) (fderiv ℝ S y w)=w:=DFunLike.congr_fun jet w
  have inj:=Function.LeftInverse.injective (show Function.LeftInverse (fderiv ℝ Q (S y)) (fderiv ℝ S y) from undo)
  obtain ⟨w,hw⟩:=tan inj
  exact ⟨inj,by dsimp only [X];rw [←hw,undo]⟩
end
end Ericksen.OneTwist
