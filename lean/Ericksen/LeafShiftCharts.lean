import Ericksen.LeafTimePrimitive

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Both shifted leaf forms of Lemma D.1, with log lapse u and log second
leaf length v. The volume constraint gives the first leaf length exp(−u−v). -/
def fullLeafMetric (u v P Q : V → ℝ) (d : V) (y A B : V) : ℝ :=
  d 0*Real.exp (2*u y)*A 0*B 0+
  d 1*Real.exp (-(2*u y+2*v y))*(A 1+P y*A 0)*(B 1+P y*B 0)+
  d 2*Real.exp (2*v y)*(A 2+Q y*A 0)*(B 2+Q y*B 0)

/-- The time-dependent translation from new coordinates into the old
physical chart. Its inverse is obtained by negating the primitive. -/
def timeLeafMap (H : ℝ → ℝ) (x : V) : V := x-H (x 0) • basisVector 1

/-- Derivative of the time-dependent translation when the primitive has rate k. -/
def timeLeafLinear (k : ℝ) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V-
  (k • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)).smulRight (basisVector 1)

/-- Smoothness, the exact derivative, and the two-sided inverse for the
leaf translation. The derivative of H enters only the time column. -/
theorem time_leaf_calculus {H : ℝ → ℝ} (sm : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (timeLeafMap H) ∧ (∀ x,HasFDerivAt (timeLeafMap H) (timeLeafLinear (deriv H (x 0))) x) ∧
    (∀ x,timeLeafMap (-H) (timeLeafMap H x)=x) ∧ (∀ x,timeLeafMap H (timeLeafMap (-H) x)=x) := by
  let pr:= (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  refine ⟨contDiff_id.sub ((sm.comp pr.contDiff).smul contDiff_const),?_,?_,?_⟩
  · intro x
    have d:=(sm.differentiable (by decide) (x 0)).hasDerivAt.comp_hasFDerivAt x pr.hasFDerivAt
    exact (hasFDerivAt_id x).sub (d.smul_const (basisVector 1))
  · intro x;funext i;simp [timeLeafMap,basisVector]
  · intro x;funext i;simp [timeLeafMap,basisVector]

/-- The time shear preserves oriented volume exactly. -/
theorem time_leaf_jacobian {H : ℝ → ℝ} (sm : ContDiff ℝ ∞ H) (x : V) : (jac (timeLeafMap H) x).det=1 := by
  simp [jac,((time_leaf_calculus sm).2.1 x).fderiv,Matrix.det_fin_three,timeLeafLinear,basisVector]

/-- Reparametrization of an actual Cartesian chart by the time translation,
with its open source, inverse placement, and positive Jacobian retained. -/
def timeLeafChart (F : Chart) (H : ℝ → ℝ) (sm : ContDiff ℝ ∞ H) (fixpt : H (F.base.coords 0)=0) : Chart where
  source := timeLeafMap H ⁻¹' F.source
  target := F.target
  openSource := F.openSource.preimage (time_leaf_calculus sm).1.continuous
  openTarget := F.openTarget
  base := F.base
  hasBase := by change timeLeafMap H F.base.coords∈F.source;simpa [timeLeafMap,fixpt] using F.hasBase
  place := fun x=>F.place ⟨timeLeafMap H x.coords⟩
  inverse := fun y=>⟨timeLeafMap (-H) (F.inverse y).coords⟩
  mapsTo := fun _ h=>F.mapsTo _ h
  inverseMapsTo := fun y hy=>by
    change timeLeafMap H (timeLeafMap (-H) _)∈F.source
    rw [(time_leaf_calculus sm).2.2.2];exact F.inverseMapsTo y hy
  leftInv := fun x hx=>by
    apply congrArg Material.mk
    change timeLeafMap (-H) (F.inverse (F.place ⟨timeLeafMap H x⟩)).coords=x
    rw [F.leftInv _ hx];exact (time_leaf_calculus sm).2.2.1 x
  rightInv := fun y hy=>by
    change F.place ⟨timeLeafMap H (timeLeafMap (-H) _)⟩=_
    rw [(time_leaf_calculus sm).2.2.2];exact F.rightInv y hy
  smooth := F.smooth.comp (time_leaf_calculus sm).1.contDiffOn (fun _ h=>h)
  smoothInverse := (time_leaf_calculus sm.neg).1.comp_contDiffOn F.smoothInverse
  oriented := fun x hx=>by
    change 0<(jac (placed F ∘ timeLeafMap H) x).det
    have df : DifferentiableAt ℝ (placed F) (timeLeafMap H x) := (F.smooth.contDiffAt (F.openSource.mem_nhds hx)).differentiableAt (by decide)
    rw [jac_comp _ _ _ df ((time_leaf_calculus sm).2.1 x).differentiableAt,det_mul,time_leaf_jacobian sm,mul_one]
    exact F.oriented _ hx

/-- Pullback of the full two-shift ruler eliminates exactly the removable
shift when its value equals the rate of the translation. -/
theorem time_leaf_metric {u v P Q : V → ℝ} (H : ℝ → ℝ) (d : V) (y A B : V)
    (rate : deriv H (y 0)=P (timeLeafMap H y)) :
    fullLeafMetric u v P Q d (timeLeafMap H y) (timeLeafLinear (deriv H (y 0)) A) (timeLeafLinear (deriv H (y 0)) B)=
    adaptedLeafMetric (u ∘ timeLeafMap H) (v ∘ timeLeafMap H) (Q ∘ timeLeafMap H) d y A B := by
  simp [fullLeafMetric,adaptedLeafMetric,timeLeafLinear,basisVector,rate]

/-- The x and y partials of any scalar are measured without rescaling by
the translated chart, at the corresponding old physical point. -/
theorem time_leaf_transverse {H : ℝ → ℝ} (sm : ContDiff ℝ ∞ H) {f : V → ℝ} {y : V}
    (df : DifferentiableAt ℝ f (timeLeafMap H y)) {i : Fin 3} (hi : i≠0) :
    pd i (f ∘ timeLeafMap H) y=pd i f (timeLeafMap H y) := by
  unfold pd;rw [(df.hasFDerivAt.comp y ((time_leaf_calculus sm).2.1 y)).fderiv,ContinuousLinearMap.comp_apply]
  have col : timeLeafLinear (deriv H (y 0)) (basisVector i)=basisVector i := by
    simp [timeLeafLinear,basisVector,Ne.symm hi]
  rw [col]
end
end Ericksen.OneTwist
