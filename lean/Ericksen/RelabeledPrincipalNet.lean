import Ericksen.NetLabelRotation
namespace Ericksen.OneTwist
open Ericksen.Phase Ericksen.Plane Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility Ericksen.OrbitPair
open scoped ContDiff
noncomputable section

/-- A signed relabeling keeps the physical placement and its marked point. -/
def netLabelFrame {d : V} (σ : Equiv.Perm (Fin 3)) (f : BasedFrame d) : BasedFrame (d ∘ σ) where
  chart := f.chart
  inc := f.inc
  axes := fun y=>f.axes y*(netLabelPose σ).Q
  frame := by
    filter_upwards [f.frame] with y ⟨det,unit,spec,reg⟩
    refine ⟨by rw [det_mul,det,(netLabelPose σ).proper,one_mul],?_,?_,?_⟩
    · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (f.axes y).transpose,unit,one_mul,(netLabelPose σ).unit]
    · rw [spec]
      unfold BlockStress.conjugate
      rw [transpose_mul]
      conv_lhs => rw [←net_label_spectrum σ d]
      simp only [Matrix.mul_assoc]
    · intro i j
      simp only [net_label_column]
      exact contDiffAt_const.mul (reg i (σ j))

/-- The signed director identity holds at every physical point. -/
theorem net_label_director {d : V} (σ : Equiv.Perm (Fin 3)) (f : BasedFrame d) (i : Fin 3) (y : V) :
    principalColumn (netLabelFrame σ f).axes i y=(netLabelMatrix σ).det • principalColumn f.axes (σ i) y := by
  ext j
  simp only [Pi.smul_apply,smul_eq_mul,principalColumn_apply]
  exact net_label_column σ _ _ _

/-- Both developments use the same rigid change of parameter and its inverse at the mark. -/
def netLabelChart (σ : Equiv.Perm (Fin 3)) (c : Chart) : Chart :=
  (netLabelPose σ).chart c ((netLabelPose σ).back c.base.coords) ((netLabelPose σ).act_back _)

/-- Pull back the old log length at the specified permuted index. -/
def netLabelLengths (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → V → ℝ) (i : Fin 3) : V → ℝ :=
  L (σ i) ∘ (netLabelPose σ).act

/-- The linear parameter change is real analytic, including at the marked point. -/
theorem net_label_analytic (σ : Equiv.Perm (Fin 3)) (x : V) : AnalyticAt ℝ (netLabelPose σ).act x := by
  have h : (netLabelPose σ).act=SourcePose.linear (netLabelPose σ).Q := by ext v i; simp [SourcePose.act,netLabelPose,SourcePose.linear]
  rw [h];exact ContinuousLinearMap.analyticAt _ _

/-- Relabeling preserves a weighted principal metric with arbitrary diagonal weights. -/
theorem net_label_metric (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → V → ℝ) (w x S T : V) :
    netMetric L w ((netLabelPose σ).act x) ((netLabelPose σ).Q.mulVec S) ((netLabelPose σ).Q.mulVec T)=
      netMetric (netLabelLengths σ L) (w ∘ σ) x S T := by
  unfold netMetric
  rw [←Equiv.sum_comp σ (fun j=>w j * Real.exp (2*L j ((netLabelPose σ).act x)) *
    (netLabelPose σ).Q.mulVec S j * (netLabelPose σ).Q.mulVec T j)]
  apply Finset.sum_congr rfl;intro i _
  simp only [net_label_component,netLabelLengths,Function.comp_apply]
  linear_combination (w (σ i)*Real.exp (2*L (σ i) ((netLabelPose σ).act x))*S i*T i)*(net_label_sign_square σ)

/-- Positive lengths, oriented column readings, both flat developments, and
the inverse-placement relation survive every permutation of the spectrum. -/
theorem physical_net_relabel {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (σ : Equiv.Perm (Fin 3)) :
    physicalPrincipalNet (netLabelFrame σ f) (netLabelChart σ F) (netLabelChart σ J) (netLabelLengths σ L) := by
  let p:=netLabelPose σ
  let x:=p.back F.base.coords
  have mark : p.act x=F.base.coords:=p.act_back _
  have tend : Tendsto p.act (𝓝 x) (𝓝 F.base.coords) :=mark ▸ (net_label_analytic σ x).continuousAt.tendsto
  refine ⟨?_,congrArg p.back net.2.1,?_,?_⟩
  · change placed F (p.act x)=f.point;rw [mark,net.1]
  · exact congrArg (fun g : V → V=>g ∘ p.act) net.2.2.1
  change ∀ᶠ z in 𝓝 x,_
  have jm : F.base.coords ∈ J.source:=net.2.1 ▸ J.hasBase
  filter_upwards [tend.eventually net.2.2.2,tend.eventually (F.openSource.mem_nhds F.hasBase),
    tend.eventually (J.openSource.mem_nhds jm)] with z ⟨reg,vol,col,met⟩ fz jz
  refine ⟨fun i=>(reg (σ i)).comp z (net_label_analytic σ z).contDiffAt, (Equiv.sum_comp σ _).trans vol,?_,?_⟩
  · intro i
    change fderiv ℝ (placed (netLabelChart σ F)) z (basisVector i)=_
    unfold netLabelChart
    rw [SourcePose.chart_derivative fz,net_label_basis,map_smul,net_label_director]
    change _ • pd (σ i) (placed F) (p.act z)=_
    rw [col,smul_comm];rfl
  · intro S T
    have metric (c : Chart) (hz : p.act z∈c.source) :
        Tilt.derivativeMetric (placed (netLabelChart σ c)) z S T =
        Tilt.derivativeMetric (placed c) (p.act z) (p.Q.mulVec S) (p.Q.mulVec T) := by
      unfold Tilt.derivativeMetric netLabelChart
      rw [SourcePose.chart_derivative hz,SourcePose.chart_derivative hz]
    exact ⟨(metric F fz).trans ((met _ _).1.trans (net_label_metric σ L _ z S T)),
      (metric J jz).trans ((met _ _).2.trans (net_label_metric σ L _ z S T))⟩
end
end Ericksen.OneTwist
