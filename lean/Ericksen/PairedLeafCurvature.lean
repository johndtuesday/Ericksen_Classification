import Ericksen.MeasuredOneShearRows

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The four Cartesian curvature rows for each original ruler, in the same
constant affine coordinates based on the actual shift value. -/
def pairedLeafRows (u v Q : V → ℝ) (z : V) (d₁ d₂ d₃ : ℝ) : Prop :=
  let A:=Real.exp (2*u z);let C:=Real.exp (-(2*u z+2*v z));let B:=Real.exp (2*v z)
  let U:=frozenReading u z (Q z);let W:=frozenReading v z (Q z);let q:=leafJet (residualShift Q z) z
  LeafFlatRows A C B U W q ∧ LeafFlatRows (d₃*A) (d₁*C) (d₂*B) U W q

/-- Both actual Euclidean developments yield their four curvature rows at
every sufficiently close mark. The shift may be nonzero at every mark. -/
theorem paired_development_rows {u v Q : V → ℝ} {z : V} (F J : Chart) (mf : z∈F.source) (mj : z∈J.source)
    {d₁ d₂ d₃ : ℝ} (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z)
    (shift : pd 2 Q =ᶠ[𝓝 z] fun _=>0)
    (meters : ∀ᶠ y in 𝓝 z,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) :
    ∀ᶠ y in 𝓝 z,pairedLeafRows u v Q y d₁ d₂ d₃ := by
  have sm (H : Chart) (m : z∈H.source) : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ (placed H) y :=
    (show ∀ᶠ y in 𝓝 z,y∈H.source from H.openSource.mem_nhds m).mono fun _ h=>H.smooth.contDiffAt (H.openSource.mem_nhds h)
  have pos (i : Fin 3) : 0<(![d₃,d₁,d₂] : V) i := by fin_cases i;exact p₃;exact p₁;exact p₂
  filter_upwards [eventually_eventually_nhds.mpr (sm F mf),eventually_eventually_nhds.mpr (sm J mj),
    eventually_eventually_nhds.mpr meters,eventually_eventually_nhds.mpr shift,su.eventually (by norm_num),
    sv.eventually (by norm_num),sq.eventually (by norm_num)] with y a b m sh u' v' q'
  constructor
  · simpa only [one_mul] using measured_one_shear_rows (fun _ => 1) (fun _=>zero_lt_one) a u' v' q' sh
      (m.mono fun _ h A B=>(h A B).1)
  · exact measured_one_shear_rows _ pos b u' v' q' sh (m.mono fun _ h A B=>(h A B).2)

/-- The physical first derivative of B⁴ Q_x for B=exp(v). -/
theorem shear_weight_derivative {v Q : V → ℝ} {z : V} (dv : DifferentiableAt ℝ v z)
    (sq : ContDiffAt ℝ 2 Q z) (i : Fin 3) :
    pd i (fun y=>Real.exp (v y)^4*pd 1 Q y) z=
      Real.exp (v z)^4*(pd i (pd 1 Q) z+4*pd 1 Q z*pd i v z) := by
  have dq : DifferentiableAt ℝ (pd 1 Q) z := ((sq.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have e:=DFunLike.congr_fun (((hasDerivAt_pow 4 (Real.exp (v z))).comp_hasFDerivAt z dv.hasFDerivAt.exp).mul dq.hasFDerivAt).fderiv (basisVector i)
  change pd i (fun y=>Real.exp (v y)^4*pd 1 Q y) z=_ at e
  rw [e];simp [pd];ring

/-- The paired Euclidean rows imply both Codazzi and normal transport for
the measured shear, before any assertion of transverse lapse or length invariance. -/
theorem measured_shear_transport {u v Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (n₂₃ : d₂≠d₃) (n₂₁ : d₂≠d₁) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z)
    (rows : pairedLeafRows u v Q z d₁ d₂ d₃) :
    let g:=fun y=>Real.exp (v y)^4*pd 1 Q y
    pd 1 g z=0 ∧ pd 0 g z=Q z*pd 2 g z := by
  obtain ⟨t,x⟩:=leaf_paired_transport (Real.exp_ne_zero _) n₂₃ n₂₁ rows.1 rows.2
  rw [residual_shift_jet sq] at t x
  dsimp only at t x
  have jq:=frozen_leaf_jets (Q z) sq
  have jv:=frozen_leaf_jets (Q z) sv
  simp only [frozenReading] at t x
  rw [jq.2 0 1 (by decide),jq.1 1,jv.1 0] at t
  rw [jq.2 1 1 (by decide),jq.1 1,jv.1 1] at x
  simp at t x
  intro g
  dsimp only [g];rw [shear_weight_derivative (sv.differentiableAt (by decide)) sq,
    shear_weight_derivative (sv.differentiableAt (by decide)) sq,shear_weight_derivative (sv.differentiableAt (by decide)) sq]
  exact ⟨by rw [x,mul_zero],by linear_combination (Real.exp (v z))^4*t⟩

end
end Ericksen.OneTwist
