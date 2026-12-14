import Ericksen.BasedFlowJets
import Ericksen.TransverseJetLimits

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

private theorem offset_jets (E : P →L[ℝ] V) (g : ℝ → P) (p : P) (sg : ContDiffAt ℝ 2 g 0) :
    let y:=fun r => E (g r-p)
    deriv y 0=E (deriv g 0) ∧ deriv (deriv y) 0=E (deriv (deriv g) 0) := by
  let y:=fun r => E (g r-p)
  have near : deriv y =ᶠ[𝓝 0] E ∘ deriv g:=by
    filter_upwards [sg.eventually (by norm_num)] with r h
    exact (E.hasFDerivAt.comp_hasDerivAt r ((h.differentiableAt (by norm_num)).hasDerivAt.sub_const p)).deriv
  have dd : DifferentiableAt ℝ (deriv g) 0:=by
    change DifferentiableAt ℝ (fun r => fderiv ℝ g r (1:ℝ)) 0
    exact ((sg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact ⟨near.self_of_nhds,near.deriv_eq.trans (E.hasFDerivAt.comp_hasDerivAt 0 dd.hasDerivAt).deriv⟩

/-- The derivative limits of any actual finite target chart lifts of based
Cartesian curves with non-orbit-parallel limiting velocity and zero limiting
acceleration pass to the developed F5 plane, on the same subsequence. -/
theorem developed_lift_jets {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (φ : ℕ → ℕ) (mono : StrictMono φ)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (X h : ℕ → ℝ → V) (v : V)
    (based : ∀ n,X n 0=0 ∧ h n 0=sliceMap m.label)
    (reg : ∀ᶠ n in atTop,ContDiffAt ℝ 2 (h n) 0)
    (matchX : ∀ᶠ n in atTop,(targetOrbitSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h n =ᶠ[𝓝 0] X n)
    (trans : ∀ a : ℝ,v≠a • q.v) (vel : Tendsto (fun n => deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n => deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    let G:=fun n => planar m.M m.K ∘ orbitProjection ∘ h n
    ∃ w : P,w≠0 ∧ Tendsto (fun n => deriv (G n) 0) atTop (𝓝 w) ∧
      Tendsto (fun n => deriv (deriv (G n)) 0) atTop (𝓝 0) := by
  let dev:=targetSectionDevelopment m D 0 0
  let E:=dev.plane
  let N:=axisForm q.v
  let B : V →L[ℝ] P:=ContinuousLinearMap.pi (fun i => dev.factor⁻¹ • axisForm (E (basisVector i)))
  have normal z : N (E z)=0:=(axisForm_apply _ _).trans (dev.normal z)
  have left z : B (E z)=z:=by
    funext i
    change dev.factor⁻¹ * axisForm (E (basisVector i)) (E z)=_
    rw [axisForm_apply,dev.inner,←mul_assoc,inv_mul_cancel₀ dev.positive.ne',one_mul]
    fin_cases i <;> simp [basisVector]
  have yn : N q.v≠0:=by rw [show N q.v=_ from axisForm_apply q.v q.v]; exact fun he => q.spatial_nonzero (dotProduct_self_eq_zero.mp he)
  let G n:=planar m.M m.K ∘ orbitProjection ∘ h n
  let p:=planar m.M m.K m.label
  let Y n r:=E (G n r-p)
  let τ n r:=h n r 2
  let f n:=g (q.index (φ n))
  let tg n:=(targetOrbitSlice q m.toMarkedCylinder (φ n)).zoomGenerator
  have cy : Tendsto (fun n => t.field (f n).point) atTop (𝓝 q.v):=q.spatial_limit.comp mono.tendsto_atTop
  have small : Tendsto (fun n => (f n).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
    ((high.comp q.increasing.tendsto_atTop).comp mono.tendsto_atTop)
  have eqs : ∀ᶠ n in atTop,
      deriv (X n) 0=E (deriv (G n) 0)+deriv (τ n) 0 • t.field (f n).point ∧
      deriv (deriv (X n)) 0=E (deriv (deriv (G n)) 0)+deriv (deriv (τ n)) 0 • t.field (f n).point+
        deriv (τ n) 0 • ((f n).scale • t.rotation (E (deriv (G n) 0)))+
        deriv (τ n) 0 • ((f n).scale • t.rotation (E (deriv (G n) 0)+deriv (τ n) 0 • t.field (f n).point)) := by
    filter_upwards [reg,matchX] with n sh eq
    have tt : τ n 0=0:=by change h n 0 2=0; rw [(based n).2,time_slice]
    have yb : Y n 0=0:=by simp [Y,G,p,Function.comp_def,(based n).2,labels_slice]
    have st : ContDiffAt ℝ 2 (τ n) 0 := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3 => ℝ) 2).contDiff.contDiffAt.comp 0 sh
    have sy : ContDiffAt ℝ 2 (Y n) 0:= (m.offsets_smooth.2.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt.comp 0 (orbitProjection.contDiff.contDiffAt.comp 0 sh)
    have base : G n=fun r => B (Y n r)+p :=by funext r; simp [Y,left]
    have sg : ContDiffAt ℝ 2 (G n) 0:=base ▸ (B.contDiff.contDiffAt.comp 0 sy).add contDiffAt_const
    obtain ⟨dy,ddy⟩:=offset_jets E (G n) p sg
    obtain ⟨d1,d2⟩:=KillingFlow.based_act_jets (tg n) (Y n) (τ n) yb tt sy st
    change (fun r => KillingFlow.act (tg n) (τ n r) (Y n r)) =ᶠ[𝓝 0] X n at eq
    rw [←eq.deriv_eq,d1,dy]
    rw [←eq.deriv.deriv_eq,d2,ddy,dy]
    exact ⟨rfl,rfl⟩
  exact transverse_flow_limits E N B normal left t.rotation cy yn small vel acc trans
    (eqs.mono fun _ he => he.1) (eqs.mono fun _ he => he.2)

end
end Ericksen.Plane
