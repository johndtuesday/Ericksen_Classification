import Ericksen.ParallelScaledCurvature
import Ericksen.ConeShellWork
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

private theorem rate_add (X : V → V) {a b : V → ℝ} {p : V}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    along X (fun z=>a z+b z) p=along X a p+along X b p :=
  DFunLike.congr_fun (da.hasFDerivAt.add db.hasFDerivAt).fderiv _
private theorem rate_mul (X : V → V) {a b : V → ℝ} {p : V}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    along X (fun z=>a z*b z) p=a p*along X b p+b p*along X a p :=
  DFunLike.congr_fun (da.hasFDerivAt.mul db.hasFDerivAt).fderiv _
private theorem rate_sub (X : V → V) {a b : V → ℝ} {p : V}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    along X (fun z=>a z-b z) p=along X a p-along X b p :=
  DFunLike.congr_fun (da.hasFDerivAt.sub db.hasFDerivAt).fderiv _
private theorem rate_neg (X : V → V) {a : V → ℝ} {p : V}
    (da : DifferentiableAt ℝ a p) : along X (fun z=>-a z) p= -along X a p :=
  DFunLike.congr_fun da.hasFDerivAt.neg.fderiv _
private theorem rate_const (X : V → V) (a : ℝ) (p : V) :
    along X (fun _=>a) p=0 :=by simp [along]
private theorem rate_congr (X : V → V) {f g : V → ℝ} {p : V}
    (h : f=ᶠ[𝓝 p] g) : along X f p=along X g p:=DFunLike.congr_fun h.fderiv_eq _

/-- On a planar section the bracket and the two flatness readings
determine both derivatives of the transverse curvature derivative. -/
theorem parallel_work_table {v m : V → V} {K B : V → ℝ} {p : V}
    (sk : ContDiffAt ℝ 2 K p) (sb : ContDiffAt ℝ 2 B p)
    (dv : DifferentiableAt ℝ v p) (dm : DifferentiableAt ℝ m p)
    (br : bracket v m p=K p • v p-B p • m p)
    (laws : ∀ᶠ z in 𝓝 p,along m K z= -(K z)^2 ∧ along v B z= -(B z)^2 ∧
      along m B z= -2*K z*B z-along v K z) :
    let Z:=along v K
    along v Z p= -3*K p*(B p)^2-5*B p*Z p ∧
    along m Z p= -3*K p*Z p-B p*(K p)^2 := by
  intro Z
  have dK:=sk.differentiableAt (by decide);have dB:=sb.differentiableAt (by decide)
  have dZ : DifferentiableAt ℝ Z p := ((sk.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply dv
  obtain ⟨mk,vb,mb⟩:=laws.self_of_nhds
  have AK:=shell_frame_commutator sk dv dm br
  have AB:=shell_frame_commutator sb dv dm br
  rw [rate_congr v (laws.mono fun _ h=>h.1)] at AK
  rw [rate_congr v (laws.mono fun _ h=>h.2.2),rate_congr m (laws.mono fun _ h=>h.2.1)] at AB
  change along v (fun z=> -2*K z*B z-Z z) p-_=_ at AB
  simp only [pow_two] at AK AB
  simp (disch:=fun_prop) only [rate_sub,rate_add,rate_mul,rate_neg,rate_const] at AK AB
  dsimp only [Z] at *
  rw [vb,mb] at AB
  rw [mk] at AK
  constructor <;> linarith only [AK,AB]

/-- The remaining commutator forces the homogeneous transverse curvature
transport law, including at zeros of either connection coefficient. -/
theorem parallel_work_transport {v m : V → V} {K B : V → ℝ} {p : V}
    (smooth : ∀ᶠ z in 𝓝 p,ContDiffAt ℝ 3 K z ∧ ContDiffAt ℝ 2 B z ∧ ContDiffAt ℝ 2 v z ∧ DifferentiableAt ℝ m z)
    (br : ∀ᶠ z in 𝓝 p,bracket v m z=K z • v z-B z • m z)
    (laws : ∀ᶠ z in 𝓝 p,along m K z= -(K z)^2 ∧ along v B z= -(B z)^2 ∧
      along m B z= -2*K z*B z-along v K z) : along v K p= -(K p*B p) := by
  let Z:=along v K
  have tab : ∀ᶠ z in 𝓝 p,along v Z z= -3*K z*(B z)^2-5*B z*Z z ∧
      along m Z z= -3*K z*Z z-B z*(K z)^2 := by
    filter_upwards [smooth,br,laws.eventually_nhds] with z ⟨sk,sb,sv,dm⟩ h l
    exact parallel_work_table (sk.of_le (by decide)) sb (sv.differentiableAt (by decide)) dm h l
  obtain ⟨sk,sb,sv,dm⟩:=smooth.self_of_nhds
  have sZ : ContDiffAt ℝ 2 Z p := (sk.fderiv_right (m:=2) (by norm_num)).clm_apply sv
  have dK:=sk.differentiableAt (by decide);have dB:=sb.differentiableAt (by decide)
  have dZ:=sZ.differentiableAt (by decide)
  have C:=shell_frame_commutator sZ (sv.differentiableAt (by decide)) dm br.self_of_nhds
  rw [rate_congr v (tab.mono fun _ h=>h.2),rate_congr m (tab.mono fun _ h=>h.1)] at C
  simp only [pow_two] at C
  simp (disch:=fun_prop) only [rate_sub,rate_add,rate_mul,rate_neg,rate_const] at C
  obtain ⟨mk,vb,mb⟩:=laws.self_of_nhds
  rw [tab.self_of_nhds.1,tab.self_of_nhds.2,mk,vb,mb] at C
  dsimp only [Z] at C
  have sq : (Z p+K p*B p)^2=0 :=by dsimp only [Z];linear_combination -C/8
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp sq)
end
end Ericksen.Repeated
