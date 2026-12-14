import Ericksen.MovingIntrinsicReciprocal

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair
open scoped ContDiff

/-- Every based C² target curve germ lifts through the moving finite flow charts on the physical tail. -/
theorem moving_target_curve_lifts {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) :
    ∀ᶠ n in atTop,∀ X : ℝ → V,X 0=0 → ContDiffAt ℝ 2 X 0 →
      ∃ h : ℝ → V,h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
        (movingTargetSlice q m.toMarkedCylinder n).flowChart ∘ h =ᶠ[𝓝 0] X := by
  let t':=movingTargetDevelopment m D 0 0
  have small : Tendsto (fun n => (g (q.index n)).scale) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  have pv : 0<dot q.v q.v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => q.spatial_nonzero (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨u,v,pu,pv,h⟩:=t'.margin_tail small pv nm
  filter_upwards [h] with n hn X zero reg
  obtain ⟨hu,hv⟩:=hn m.label (mem_ball_self D.positive)
  exact orbit_curve_lift (movingTargetSlice q m.toMarkedCylinder n) m.label ((D.jets 2).2.regular n _ (mem_ball_self D.positive))
    (abs_pos.mp (pu.trans_le hu)) (abs_pos.mp (pv.trans_le hv)) X (zero.trans (t'.based n).symm) reg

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
theorem moving_developed_lift_jets {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (φ : ℕ → ℕ) (mono : StrictMono φ)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (X h : ℕ → ℝ → V) (v : V)
    (based : ∀ n,X n 0=0 ∧ h n 0=sliceMap m.label)
    (reg : ∀ᶠ n in atTop,ContDiffAt ℝ 2 (h n) 0)
    (matchX : ∀ᶠ n in atTop,(movingTargetSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h n =ᶠ[𝓝 0] X n)
    (trans : ∀ a : ℝ,v≠a • q.v) (vel : Tendsto (fun n => deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n => deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    let G:=fun n => planar m.M m.K ∘ orbitProjection ∘ h n
    ∃ w : P,w≠0 ∧ Tendsto (fun n => deriv (G n) 0) atTop (𝓝 w) ∧
      Tendsto (fun n => deriv (deriv (G n)) 0) atTop (𝓝 0) := by
  let dev:=movingTargetDevelopment m D 0 0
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
  let tg n:=(movingTargetSlice q m.toMarkedCylinder (φ n)).zoomGenerator
  have cy : Tendsto (fun n => (t.motion (q.index (φ n))).field (f n).point) atTop (𝓝 q.v):=(moving_slice_velocities (q:=q) m.toMarkedCylinder).2.comp mono.tendsto_atTop
  have small : Tendsto (fun n => (f n).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
    ((high.comp q.increasing.tendsto_atTop).comp mono.tendsto_atTop)
  have eqs : ∀ᶠ n in atTop,
      deriv (X n) 0=E (deriv (G n) 0)+deriv (τ n) 0 • (t.motion (q.index (φ n))).field (f n).point ∧
      deriv (deriv (X n)) 0=E (deriv (deriv (G n)) 0)+deriv (deriv (τ n)) 0 • (t.motion (q.index (φ n))).field (f n).point+
        deriv (τ n) 0 • ((f n).scale • t.nominal.rotation (E (deriv (G n) 0)))+
        deriv (τ n) 0 • ((f n).scale • t.nominal.rotation (E (deriv (G n) 0)+deriv (τ n) 0 • (t.motion (q.index (φ n))).field (f n).point)) := by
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
  exact transverse_flow_limits E N B normal left t.nominal.rotation cy yn small vel acc trans
    (eqs.mono fun _ he => he.1) (eqs.mono fun _ he => he.2)

/-- Choosing the moving lifts preserves the transverse straight limit of the developed curve jets. -/
theorem moving_straight_curve_lifts {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (φ : ℕ → ℕ) (mono : StrictMono φ)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (X : ℕ → ℝ → V) (based : ∀ n,X n 0=0) (reg : ∀ n,ContDiffAt ℝ 2 (X n) 0)
    (v : V) (trans : ∀ a : ℝ,v≠a • q.v) (vel : Tendsto (fun n => deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n => deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    ∃ h : ℕ → ℝ → V,(∀ n,h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0) ∧
      (∀ᶠ n in atTop,(movingTargetSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h n =ᶠ[𝓝 0] X n) ∧
      let G:=fun n => planar m.M m.K ∘ orbitProjection ∘ h n
      ∃ w : P,w≠0 ∧ Tendsto (fun n => deriv (G n) 0) atTop (𝓝 w) ∧
        Tendsto (fun n => deriv (deriv (G n)) 0) atTop (𝓝 0) := by
  classical
  let Good (n : ℕ) (h : ℝ → V):=h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
    (movingTargetSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h =ᶠ[𝓝 0] X n
  have good : ∀ᶠ n in atTop,∃ h,Good n h := (mono.tendsto_atTop.eventually
    (moving_target_curve_lifts m D high)).mono fun n h => h _ (based n) (reg n)
  let h n : ℝ → V:=if v : ∃ h,Good n h then v.choose else fun _ => sliceMap m.label
  have chosen n (hn : ∃ h,Good n h) : Good n (h n):=by simpa only [h,dif_pos hn] using hn.choose_spec
  have all n : h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0:=by
    by_cases v : ∃ h,Good n h
    · exact ⟨(chosen n v).1,(chosen n v).2.1⟩
    · simp only [h,dif_neg v]; exact ⟨trivial,contDiffAt_const⟩
  have matchX:=good.mono (fun n hn => (chosen n hn).2.2)
  exact ⟨h,all,matchX,moving_developed_lift_jets m D φ mono high X h v
    (fun n => ⟨based n,(all n).1⟩) (Eventually.of_forall fun n => (all n).2) matchX trans vel acc⟩


end
end Ericksen.Plane.ScrewExterior
