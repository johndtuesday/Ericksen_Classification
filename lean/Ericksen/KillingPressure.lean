import Ericksen.PhysicalZoomChart
import Ericksen.FrameStress

namespace Ericksen.Phase
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame KillingFlow
noncomputable section

/-- A finite Cartesian isometry for each time of the affine Killing flow. -/
def flowMotion (g : Generator 0) (t : ℝ) : Motion :=
  ⟨rotationMatrix g t,orthogonal g t,act g t 0⟩

theorem flowMotion_act (g : Generator 0) (t : ℝ) (y : V) : (flowMotion g t).act y=act g t y := by
  change (rotationMatrix g t).mulVec y+act g t 0=_
  rw [matrix_action]
  have e : (y,(1:ℝ))=((y,0):H)+(0,1) := by simp
  conv_rhs => unfold act; rw [e,map_add]
  rfl

private lemma act_cont (g : Generator 0) : Continuous (fun p : V × ℝ => act g p.2 p.1) := by
  have e := ((smooth g 1).continuous.comp (continuous_snd : Continuous (Prod.snd : V × ℝ → ℝ))).clm_apply
    (continuous_fst.prodMk (continuous_const (y := (1:ℝ))))
  exact e.fst

/-- Infinitesimal intertwining of two Killing fields on a physical germ
gives finite intertwining jointly in initial position and time. -/
theorem physical_flow_match (g h : Generator 0) (f : V → V) {x : V}
    (law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y (g.field y)=h.field (f y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0), f (act g z.2 z.1)=act h z.2 (f z.1) := by
  have near : Tendsto (fun z : V × ℝ => act g z.2 z.1) (𝓝 (x,0)) (𝓝 x) := by
    simpa only [act_zero] using (act_cont g).continuousAt (x := (x,0)).tendsto
  obtain ⟨U,hU,T,hT,sub⟩ := mem_nhds_prod_iff.mp (near.eventually law)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp hT
  let I := ball (0:ℝ) r
  have zero : (0:ℝ)∈I := mem_ball_self hr
  filter_upwards [prod_mem_nhds hU (isOpen_ball.mem_nhds zero)] with z hz
  obtain ⟨y,t⟩ := z
  apply flow_unique h isOpen_ball (convex_ball _ _).isPreconnected (r₀ := 0) (h₀ := zero)
    (a := fun u => f (act g u y)) (b := fun u => act h u (f y)) _ _ (by simp only [act_zero]) hz.2
  · intro u hu
    obtain ⟨df,e⟩ := sub (show (y,u)∈U ×ˢ T from ⟨hz.1,small hu⟩)
    exact e ▸ df.hasFDerivAt.comp_hasDerivAt u (act_time g u y)
  · intro u _; exact act_time h u _

private lemma act_reg (g : Generator 0) (t : ℝ) (y : V) :
    HasFDerivAt (act g t) (linearPart g t) y := by
  have eq : act g t=fun z => linearPart g t z+act g t 0 :=
    funext fun z => (flowMotion_act g t z).symm.trans (by simp [Motion.act,flowMotion,matrix_action])
  rw [eq]; exact (linearPart g t).hasFDerivAt.add_const _

private lemma fix_time {x : V} {t : ℝ} : Tendsto (fun y : V => (y,t)) (𝓝 x) (𝓝 (x,t)) :=
  continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds

theorem metric_flow_covariance (g h : Generator 0) (f : V → V) {x : V}
    (law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y (g.field y)=h.field (f y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0), pullMetric f (act g z.2 z.1)=
      rotationMatrix g z.2 * pullMetric f z.1 * (rotationMatrix g z.2).transpose := by
  have near : Tendsto (fun z : V × ℝ => act g z.2 z.1) (𝓝 (x,0)) (𝓝 x) := by
    simpa only [act_zero] using (act_cont g).continuousAt (x := (x,0)).tendsto
  have matched := physical_flow_match g h f law
  filter_upwards [eventually_eventually_nhds.mpr matched,continuousAt_fst.tendsto.eventually law,
    near.eventually law] with z germ df db
  let Q := rotationMatrix g z.2
  let R := rotationMatrix h z.2
  let A := chartJac f (act g z.2 z.1)
  let B := chartJac f z.1
  have eq : f ∘ (flowMotion g z.2).act =ᶠ[𝓝 z.1] (flowMotion h z.2).act ∘ f := by
    filter_upwards [fix_time.eventually germ] with y hy
    simpa only [Function.comp_apply,flowMotion_act] using hy
  have mat : A*Q=R*B := by
    have db' : DifferentiableAt ℝ f ((flowMotion g z.2).act z.1) := flowMotion_act _ _ _ ▸ db.1
    change chartJac f (act g z.2 z.1)*_= _*chartJac f z.1
    rw [chartJac_eq db.1,chartJac_eq df.1,← flowMotion_act]
    change Cartesian.jac f _*(flowMotion g z.2).Q=(flowMotion h z.2).Q*Cartesian.jac f _
    rw [← Motion.jac_act _ z.1,← Motion.jac_act _ (f z.1),← Cartesian.jac_comp _ _ _ db' ((Motion.act_deriv _ _).differentiableAt),
      ← Cartesian.jac_comp _ _ _ ((Motion.act_deriv _ _).differentiableAt) df.1]
    unfold Cartesian.jac; rw [eq.fderiv_eq]
  have back : A=R*B*Q.transpose := by rw [← mat,Matrix.mul_assoc,mul_eq_one_comm.mpr (orthogonal _ _),mul_one]
  change A.transpose*A=Q*(B.transpose*B)*Q.transpose
  rw [back,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc R.transpose R,orthogonal,R,one_mul]

/-- The metric force transforms as a vector on a full position-time germ. -/
theorem force_flow_covariance (g h : Generator 0) (f : V → V) {x : V} (reg : ContDiffAt ℝ 2 f x)
    (law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y (g.field y)=h.field (f y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0), divergence (pullMetric f) (act g z.2 z.1)=
      linearPart g z.2 (divergence (pullMetric f) z.1) := by
  let T := pullMetric f
  filter_upwards [eventually_eventually_nhds.mpr (metric_flow_covariance g h f law),
    continuousAt_fst.tendsto.eventually (reg.eventually (by norm_num))] with z germ dz
  let M := flowMotion g z.2
  have fixed := (fix_time (t := z.2) (x := z.1)).eventually germ
  have eq : T =ᶠ[𝓝 (M.act z.1)] M.pushStress T := by
    rw [← M.map_act]; apply Filter.eventually_map.mpr
    filter_upwards [fixed] with y hy
    change T (M.act y)=M.Q*T (M.undo (M.act y))*M.Q.transpose
    rw [M.undo_act,show M.act y=act g z.2 y from flowMotion_act _ _ _]; exact hy
  have divEq : divergence T (M.act z.1)=divergence (M.pushStress T) (M.act z.1) := by
    funext i; apply Finset.sum_congr rfl; intro j _
    have row : (fun y => T y i j) =ᶠ[𝓝 (M.act z.1)] fun y => M.pushStress T y i j := eq.mono fun _ e => congrFun (congrFun e i) j
    exact DFunLike.congr_fun (row.fderiv_eq (𝕜 := ℝ)) _
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y => T y i) (M.undo (M.act z.1)) := by
    rw [M.undo_act]; exact differentiableAt_pi.mpr (pullMetric_diff f dz i)
  rw [← flowMotion_act]
  exact divEq.trans ((divergence_pushStress M T _ hd).trans (by rw [M.undo_act]; exact matrix_action _ _ _))

/-- The pressure differential is completely determined by its balanced
Cartesian components on the actual pressure neighborhood. -/
theorem pressure_reads_force {T : V → Mat} {p : V → ℝ} {x : V} (b : pressureBalances T p x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y ∧ ∀ v, fderiv ℝ p y v=dot (divergence T y) v := by
  filter_upwards [b] with y h
  refine ⟨h.1,fun v => ?_⟩
  conv_lhs => rw [← Cartesian.basis_sum v,map_sum]
  simp only [map_smul,smul_eq_mul,← h.2,dot,mul_comm]

def forceSlope (f : V → V) (g : Generator 0) (y : V) := dot (divergence (pullMetric f) y) (g.field y)

set_option maxHeartbeats 900000 in
/-- Local pressure exactness and a common Killing motion make the
longitudinal force constant in every spatial direction near the marked point. -/
theorem forceSlope_germ (g h : Generator 0) (f : V → V) {x : V} (reg : ContDiffAt ℝ 2 f x)
    (law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y (g.field y)=h.field (f y))
    {p : V → ℝ} (bal : pressureBalances (pullMetric f) p x) :
    forceSlope f g =ᶠ[𝓝 x] fun _ => forceSlope f g x := by
  have near : Tendsto (fun z : V × ℝ => act g z.2 z.1) (𝓝 (x,0)) (𝓝 x) := by
    simpa only [act_zero] using (act_cont g).continuousAt (x := (x,0)).tendsto
  let diff := fun (t : ℝ) (y : V) => p (act g t y)-p y
  have flat : ∀ᶠ z : V × ℝ in 𝓝 (x,0), HasFDerivAt (𝕜 := ℝ) (diff z.2) 0 z.1 := by
    filter_upwards [near.eventually (pressure_reads_force bal),continuousAt_fst.tendsto.eventually (pressure_reads_force bal),
      force_flow_covariance g h f reg law] with z endp startp cov
    have dd := (endp.1.hasFDerivAt.comp z.1 (act_reg g z.2 z.1)).sub startp.1.hasFDerivAt
    apply dd.congr_fderiv
    ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,endp.2,startp.2,cov,dot_preserved,
      sub_self,ContinuousLinearMap.zero_apply]
  obtain ⟨U,hU,I,hI,cover⟩ := mem_nhds_prod_iff.mp flat
  obtain ⟨r,hr,ballU⟩ := Metric.mem_nhds_iff.mp hU
  let B := ball x r
  have bx : x∈B := mem_ball_self hr
  filter_upwards [isOpen_ball.mem_nhds bx,pressure_reads_force bal] with y by' py
  have same : (fun t => diff t y) =ᶠ[𝓝 0] fun t => diff t x := by
    filter_upwards [hI] with t ht
    have zero (z) (hz : z∈B) : HasFDerivAt (𝕜 := ℝ) (diff t) 0 z := @cover (z,t) ⟨ballU hz,ht⟩
    exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := diff t) (convex_ball _ _).isPreconnected
      (fun z hz => (zero z hz).differentiableAt.differentiableWithinAt) (fun {z} hz => (zero z hz).fderiv) by' bx
  have px := (pressure_reads_force bal).self_of_nhds
  have d (z : V) (pz : DifferentiableAt ℝ p z) : HasDerivAt (fun t => diff t z) (fderiv ℝ p z (g.field z)) 0 := by
    have p' : DifferentiableAt ℝ p (act g 0 z) := act_zero _ _ ▸ pz
    simpa only [diff,Function.comp_def,act_zero] using (p'.hasFDerivAt.comp_hasDerivAt 0 (act_time g 0 z)).sub_const (p z)
  have e := (d y py.1).unique ((d x px.1).congr_of_eventuallyEq same)
  simpa only [forceSlope,py.2,px.2] using e

end
end Ericksen.Phase
