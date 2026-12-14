import Ericksen.RelabeledPrincipalNet
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility Ericksen.OrbitPair Ericksen.Plane
noncomputable section

/-- A directed log-length rate vanishes throughout a neighborhood of the mark. -/
def netZeroRate (L : Fin 3 → V → ℝ) (x : V) (i j : Fin 3) : Prop :=
  ∀ᶠ z in 𝓝 x,netD L i (L j) z=0

/-- A relabeled coordinate rate is the corresponding original rate times the orientation sign. -/
theorem net_label_rate (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → V → ℝ) (i j : Fin 3) (x : V)
    (reg : DifferentiableAt ℝ (L (σ j)) ((netLabelPose σ).act x)) :
    netD (netLabelLengths σ L) i (netLabelLengths σ L j) x=
      (netLabelMatrix σ).det*netD L (σ i) (L (σ j)) ((netLabelPose σ).act x) := by
  let p:=netLabelPose σ
  have der : HasFDerivAt p.act (SourcePose.linear p.Q) x := (SourcePose.linear p.Q).hasFDerivAt.add_const p.shift
  rw [netD_eq,netD_eq]
  unfold pd netLabelLengths
  rw [fderiv_comp _ reg der.differentiableAt,der.fderiv]
  change _ * (fderiv ℝ _ _ (p.Q.mulVec (basisVector i)))=_
  rw [net_label_basis,map_smul]
  simp only [Function.comp_apply,smul_eq_mul];ring

/-- A germ vanishes after relabeling exactly when its specified original germ vanishes. -/
theorem net_label_zero_iff (σ : Equiv.Perm (Fin 3)) {L : Fin 3 → V → ℝ} {x : V}
    (reg : ∀ᶠ z in 𝓝 x,∀ i,DifferentiableAt ℝ (L i) z) (i j : Fin 3) :
    netZeroRate (netLabelLengths σ L) ((netLabelPose σ).back x) i j ↔ netZeroRate L x (σ i) (σ j) := by
  let p:=netLabelPose σ
  have fw : Tendsto p.act (𝓝 (p.back x)) (𝓝 x):= by simpa only [OrbitPair.SourcePose.act_back] using (net_label_analytic σ ((netLabelPose σ).back x)).continuousAt.tendsto
  have bw : Continuous p.back := (SourcePose.linear p.Q.transpose).continuous.comp (continuous_id.sub continuous_const)
  have nz : (netLabelMatrix σ).det≠0:=by intro h;simpa [h] using net_label_sign_square σ
  constructor
  · intro h
    filter_upwards [bw.continuousAt.tendsto.eventually h,reg] with z zero dz
    have rate:=net_label_rate σ L i j (p.back z) (by change DifferentiableAt ℝ _ (p.act (p.back z)); rw [p.act_back]; exact dz _)
    rw [show (netLabelPose σ).act (p.back z)=z from p.act_back z,zero] at rate
    exact (mul_eq_zero.mp rate.symm).resolve_left nz
  · intro h
    filter_upwards [fw.eventually h,fw.eventually reg] with z zero dz
    rw [net_label_rate σ L i j z (dz _),zero,mul_zero]

/-- The analytic log lengths may be transported from the ordered spectrum even when
the permuted gap ratio changes sign. -/
theorem net_label_lengths_analytic (σ : Equiv.Perm (Fin 3)) {L : Fin 3 → V → ℝ} {x : V}
    (an : ∀ i,AnalyticAt ℝ (L i) x) (j : Fin 3) :
    AnalyticAt ℝ (netLabelLengths σ L j) ((netLabelPose σ).back x) := by
  apply AnalyticAt.comp _ (net_label_analytic σ _)
  rw [(netLabelPose σ).act_back];exact an _
end
end Ericksen.OneTwist
