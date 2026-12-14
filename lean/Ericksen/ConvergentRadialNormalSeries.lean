import Ericksen.StableFormalNormalSeries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

def chartTruncate (p : FormalMultilinearSeries ℝ D E) (m : ℕ) : FormalMultilinearSeries ℝ D E :=
  fun k => if k<m then p k else 0

theorem chartTruncate_series (p : FormalMultilinearSeries ℝ D E) (m : ℕ) :
    HasFPowerSeriesAt (p.partialSum m) (chartTruncate p m) 0 := by
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt (r:=1)
  apply HasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall (n:=m)
  apply HasFiniteFPowerSeriesOnBall.mk' (fun k hk => by simp [chartTruncate,not_lt.mpr hk]) zero_lt_one
  intro y _
  simp only [zero_add,FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro i hi; simp [chartTruncate,Finset.mem_range.mp hi]

/-- An analytic function whose norm vanishes to all orders at zero vanishes on a neighborhood. -/
theorem analytic_flat_zero {f : D → E} (ana : AnalyticAt ℝ f 0) (flat : ∀ k,jetOrder f k) :
    ∀ᶠ v in 𝓝 0,f v=0 := by
  obtain ⟨p,hp⟩ := ana
  have hz k (v : D) := taylor_below_order hp (flat (k+1)) k (Nat.lt_succ_self _) v
  filter_upwards [hp.eventually_hasSum_sub] with v hv
  simpa [hz] using hv.unique (show HasSum (fun j => p j fun _ => v-0) 0 by simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0:E)) 0))

theorem chartTruncate_derivative_order [CompleteSpace E] {F : D → E} {p : FormalMultilinearSeries ℝ D E}
    (hp : HasFPowerSeriesAt F p 0) (m : ℕ) :
    jetOrder (fun u => fderiv ℝ F u-fderiv ℝ (p.partialSum (m+1)) u) m := by
  have hg := chartTruncate_series p (m+1)
  obtain ⟨r,hr⟩ := hp.sub hg
  have h := hr.fderiv.hasFPowerSeriesAt.isBigO_sub_partialSum_pow m
  let t := p-chartTruncate p (m+1)
  have z (u : D) : t.derivSeries.partialSum m u=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have lo := Finset.mem_range.mp hk
    rw [t.derivSeries_eq_zero (show t (k+1)=0 by simp [t,chartTruncate,Nat.succ_lt_succ lo])]
    rfl
  have out : jetOrder (fderiv ℝ (fun u => F u-p.partialSum (m+1) u)) m := by
    change ((fun u => fderiv ℝ (fun u => F u-p.partialSum (m+1) u) u) =O[𝓝 0] fun u => ‖u‖^m)
    simpa only [zero_add,z,sub_zero,t] using h
  apply out.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hp.analyticAt.eventually_analyticAt,hg.analyticAt.eventually_analyticAt] with u a b
  exact (a.differentiableAt.hasFDerivAt.sub b.differentiableAt.hasFDerivAt).fderiv

/-- A positive radius for any series satisfying the finite coefficient equations suffices
for exact analytic invariance. No uniform constants for the finite truncation defects are assumed. -/
theorem convergent_stable_normal_chart [CompleteSpace E] (A : EndR)
    (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) {R : E → E} (ana : AnalyticAt ℝ R 0)
    {p : FormalMultilinearSeries ℝ (stableDomain A) E} (spec : formalStableChart A Q R p) (rad : 0<p.radius) :
    AnalyticAt ℝ p.sum 0 ∧ p.sum 0=0 ∧ (∀ v : stableDomain A,fderiv ℝ p.sum 0 v=v.1.val+v.2.val) ∧
      ∀ᶠ v in 𝓝 0, fderiv ℝ p.sum v (-v.1,(-2:ℝ) • v.2+Q v.1 v.1)=R (p.sum v) := by
  have hp := (p.hasFPowerSeriesOnBall rad).hasFPowerSeriesAt
  obtain ⟨cz,lin,orders⟩ := spec
  have mark : p.sum 0=0 := by rw [←hp.coeff_zero (fun _ => 0),cz]; rfl
  refine ⟨hp.analyticAt,mark,fun v => ?_,?_⟩
  · rw [hp.hasFDerivAt.fderiv]
    exact lin v
  apply Filter.Eventually.mono (analytic_flat_zero (normalDefect_analytic A Q ana hp.analyticAt mark) ?_)
  · intro v h; exact sub_eq_zero.mp (by simpa only [normalDefect,normalVelocity_formula] using h)
  intro k
  let m := k+3
  let F := p.partialSum m
  let U := fun v => p.sum v-F v
  have hu : jetOrder U m := by simpa [jetOrder,U,F] using hp.isBigO_sub_partialSum_pow m
  have hf := (chartTruncate_series p m).analyticAt
  have fz : F 0=0 := by
    change p.partialSum m 0=0
    rw [←(chartTruncate_series p m).coeff_zero (fun _ => 0)]
    simp [chartTruncate,m,cz]
  have f1 : jetOrder F 1 := by simpa [jetOrder,fz,F] using hf.differentiableAt.isBigO_sub.norm_right
  have uc : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa only [U,mark,show p.partialSum m 0=0 from fz,sub_self] using (hp.analyticAt.continuousAt.sub hf.continuousAt).tendsto
  have fc : Tendsto F (𝓝 0) (𝓝 0) := fz ▸ hf.continuousAt.tendsto
  have inc := analytic_increment_order ana f1 hu (by dsimp [m]; omega) fc uc
  have diffR : jetOrder (fun v => R (p.sum v)-R (F v)) m := by
    have linear := ((fderiv ℝ R 0).isBigO_comp U (𝓝 0)).trans hu
    apply ((jetOrder_weaken inc (Nat.le_succ m)).add linear).congr_left
    intro v; dsimp [U]; rw [show F v+(p.sum v-F v)=p.sum v by abel]; abel
  have hv : jetOrder (normalVelocity A Q) 1 := by
    have a : AnalyticAt ℝ (normalVelocity A Q) 0 := jetChart_analytic _ _ _
    have vz : normalVelocity A Q 0=0 := by simp [normalVelocity_formula]
    simpa only [jetOrder,vz,sub_zero,pow_one] using a.differentiableAt.isBigO_sub.norm_right
  have d := chartTruncate_derivative_order hp (k+2)
  have diffF := jetOrder_bilinear (ContinuousLinearMap.id ℝ (stableDomain A →L[ℝ] E)) d hv
  apply jetOrder_weaken (n:=m) _ (by dsimp [m]; omega)
  apply (((orders k).add diffF).sub diffR).congr_left
  intro v
  simp only [Pi.add_apply,Pi.sub_apply,normalDefect,ContinuousLinearMap.id_apply,ContinuousLinearMap.sub_apply,F,m]
  abel
end
end Ericksen.Plane.CylinderModes
