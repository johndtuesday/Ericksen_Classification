import Ericksen.PhysicalNullPencil
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The three components of a Cartesian displacement read the three
ordinary partial derivatives of a scalar. -/
theorem null_full_reading (f : V → ℝ) (p v : V) :
    fderiv ℝ f p v=v 0*pd 0 f p+v 1*pd 1 f p+v 2*pd 2 f p := by
  have e : v=v 0 • basisVector 0+v 1 • basisVector 1+v 2 • basisVector 2 := by
    funext i;fin_cases i <;> simp [basisVector]
  conv_lhs => rw [e,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

/-- Pullback by the moving chart differentiates in material time at
fixed principal labels and includes both actual chart velocities. -/
theorem null_forward_partial {L : Fin 3 → V → ℝ} {t p : V} {Z f : V → ℝ} {K : PartialHomeomorph V V}
    (ch : isMovingMiddlePoleChart L t p Z K) (af : AnalyticAt ℝ f (K p)) :
    ∀ᶠ y in 𝓝 p,∀ i,pd i (f ∘ K) y=basisVector i 1*pd 0 f (K y)+
      pd i (netLapse L 1) y*pd 1 f (K y)+pd i Z y*pd 2 f (K y) := by
  filter_upwards [(moving_chart_readings ch).2.2,ch.2.2.1.eventually_analyticAt,
    ch.2.2.1.continuousAt.tendsto.eventually af.eventually_analyticAt] with y read fw g
  intro i
  unfold pd
  rw [fderiv_comp y g.differentiableAt fw.differentiableAt,ContinuousLinearMap.comp_apply,read,null_full_reading]
  rfl

/-- Vanishing of both material spatial partials of the pullback gives
vanishing of both developed spatial partials, using the true inverse. -/
theorem null_push_stationary {L : Fin 3 → V → ℝ} {t p : V} {Z f : V → ℝ} {K : PartialHomeomorph V V}
    (ch : isMovingMiddlePoleChart L t p Z K) (af : AnalyticAt ℝ f (K p))
    (zero : ∀ᶠ y in 𝓝 p,pd 0 (f ∘ K) y=0 ∧ pd 2 (f ∘ K) y=0) :
    ∀ᶠ y in 𝓝 (K p),∀ i : Fin 3,i≠0 → pd i f y=0 := by
  have back:=ch.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv ch.2.1] using back.continuousAt.tendsto
  have same : (f ∘ K) ∘ K.symm =ᶠ[𝓝 (K p)] f := by
    filter_upwards [K.open_target.mem_nhds (K.map_source ch.2.1)] with y hy;exact congrArg f (K.right_inv hy)
  filter_upwards [lim.eventually (zero.and (af.comp ch.2.2.1).eventually_analyticAt),
    back.eventually_analyticAt,null_inverse_frame ch,eventually_eventually_nhds.mpr same] with y h ai inv eq
  intro i hi
  rw [←pd_congr eq i,pd,fderiv_comp y h.2.differentiableAt ai.differentiableAt,ContinuousLinearMap.comp_apply]
  have tang : nullInverseColumn K i y 1=0 := by rw [(inv i).2];simp [basisVector,hi,Ne.symm hi]
  change fderiv ℝ (f ∘ K) (K.symm y) (nullInverseColumn K i y)=0
  rw [null_leaf_reading_apply _ _ _ tang,nullLeafReading,h.1.1,h.1.2];ring

/-- A time function differentiated at fixed principal time has zero
spatial derivative, including after a change of time origin. -/
theorem null_principal_time_partial {k : ℝ → ℝ} {y : V} (ak : AnalyticAt ℝ k (y 1))
    {i : Fin 3} (hi : i≠1) : pd i (fun z : V=>k (z 1)) y=0 := by
  let T := (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
  change fderiv ℝ (k ∘ T) y (basisVector i)=0
  rw [fderiv_comp y ak.differentiableAt T.differentiableAt,T.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ k (y 1) (basisVector i 1)=0
  simp [basisVector,hi,Ne.symm hi]

end
end Ericksen.OneTwist
