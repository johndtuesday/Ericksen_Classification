import Ericksen.RepeatedSphereRates
namespace Ericksen.Repeated
open Filter Topology
open scoped ContDiff
noncomputable section

private theorem rate_add (X : SurfacePoint → SurfacePoint) {a b : SurfacePoint → ℝ} {p : SurfacePoint}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    surfaceRate X (fun z=>a z+b z) p=surfaceRate X a p+surfaceRate X b p :=
  DFunLike.congr_fun (da.hasFDerivAt.add db.hasFDerivAt).fderiv _
private theorem rate_mul (X : SurfacePoint → SurfacePoint) {a b : SurfacePoint → ℝ} {p : SurfacePoint}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    surfaceRate X (fun z=>a z*b z) p=a p*surfaceRate X b p+b p*surfaceRate X a p :=
  DFunLike.congr_fun (da.hasFDerivAt.mul db.hasFDerivAt).fderiv _
private theorem rate_sub (X : SurfacePoint → SurfacePoint) {a b : SurfacePoint → ℝ} {p : SurfacePoint}
    (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    surfaceRate X (fun z=>a z-b z) p=surfaceRate X a p-surfaceRate X b p :=
  DFunLike.congr_fun (da.hasFDerivAt.sub db.hasFDerivAt).fderiv _
private theorem rate_neg (X : SurfacePoint → SurfacePoint) {a : SurfacePoint → ℝ} {p : SurfacePoint}
    (da : DifferentiableAt ℝ a p) : surfaceRate X (fun z=>-a z) p= -surfaceRate X a p :=
  DFunLike.congr_fun da.hasFDerivAt.neg.fderiv _
private theorem rate_const (X : SurfacePoint → SurfacePoint) (a : ℝ) (p : SurfacePoint) :
    surfaceRate X (fun _=>a) p=0 :=by simp [surfaceRate]
private theorem rate_congr (X : SurfacePoint → SurfacePoint) {f g : SurfacePoint → ℝ} {p : SurfacePoint}
    (h : f=ᶠ[𝓝 p] g) : surfaceRate X f p=surfaceRate X g p:=DFunLike.congr_fun h.fderiv_eq _

/-- The angular bracket applied to B and K determines both derivatives of Z=vK.
The input is the separated curvature and closed-work system on a neighborhood. -/
theorem spherical_work_table {v m : SurfacePoint → SurfacePoint} {K B : SurfacePoint → ℝ} {p : SurfacePoint}
    (sk : ContDiffAt ℝ 2 K p) (sb : ContDiffAt ℝ 2 B p)
    (dv : DifferentiableAt ℝ v p) (dm : DifferentiableAt ℝ m p)
    (br : surfaceBracket v m p=K p • v p-B p • m p)
    (laws : ∀ᶠ z in 𝓝 p,surfaceRate m K z= -(K z)^2 ∧ surfaceRate v B z= -1-(B z)^2 ∧
      surfaceRate m B z= -2*K z*B z-surfaceRate v K z) :
    let Z:=surfaceRate v K
    surfaceRate v Z p=3*K p-3*K p*(B p)^2-5*B p*Z p ∧
    surfaceRate m Z p= -3*K p*Z p-B p*(K p)^2 := by
  intro Z
  have dK:=sk.differentiableAt (by decide);have dB:=sb.differentiableAt (by decide)
  have dZ : DifferentiableAt ℝ Z p := ((sk.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply dv
  obtain ⟨mk,vb,mb⟩:=laws.self_of_nhds
  have AK:=surface_frame_commutator sk dv dm br
  have AB:=surface_frame_commutator sb dv dm br
  rw [rate_congr v (laws.mono fun _ h=>h.1)] at AK
  rw [rate_congr v (laws.mono fun _ h=>h.2.2),rate_congr m (laws.mono fun _ h=>h.2.1)] at AB
  change surfaceRate v (fun z=> -2*K z*B z-Z z) p-_=_ at AB
  simp only [pow_two] at AK AB
  simp (disch:=fun_prop) only [rate_sub,rate_add,rate_mul,rate_neg,rate_const] at AK AB
  dsimp only [Z] at *
  rw [vb,mb] at AB
  rw [mk] at AK
  constructor <;> linarith only [AK,AB]

/-- Commuting the determined Z column forces the sum of two real squares to vanish. -/
theorem spherical_work_obstruction {v m : SurfacePoint → SurfacePoint} {K B : SurfacePoint → ℝ} {p : SurfacePoint}
    (smooth : ∀ᶠ z in 𝓝 p,ContDiffAt ℝ 3 K z ∧ ContDiffAt ℝ 2 B z ∧ ContDiffAt ℝ 2 v z ∧ DifferentiableAt ℝ m z)
    (br : ∀ᶠ z in 𝓝 p,surfaceBracket v m z=K z • v z-B z • m z)
    (laws : ∀ᶠ z in 𝓝 p,surfaceRate m K z= -(K z)^2 ∧ surfaceRate v B z= -1-(B z)^2 ∧
      surfaceRate m B z= -2*K z*B z-surfaceRate v K z) : K p=0 ∧ surfaceRate v K p=0 := by
  let Z:=surfaceRate v K
  have tab : ∀ᶠ z in 𝓝 p,surfaceRate v Z z=3*K z-3*K z*(B z)^2-5*B z*Z z ∧
      surfaceRate m Z z= -3*K z*Z z-B z*(K z)^2 := by
    filter_upwards [smooth,br,laws.eventually_nhds] with z ⟨sk,sb,sv,dm⟩ h l
    exact spherical_work_table (sk.of_le (by decide)) sb (sv.differentiableAt (by decide)) dm h l
  obtain ⟨sk,sb,sv,dm⟩:=smooth.self_of_nhds
  have sZ : ContDiffAt ℝ 2 Z p := (sk.fderiv_right (m:=2) (by norm_num)).clm_apply sv
  have dK:=sk.differentiableAt (by decide);have dB:=sb.differentiableAt (by decide)
  have dZ:=sZ.differentiableAt (by decide)
  have C:=surface_frame_commutator sZ (sv.differentiableAt (by decide)) dm br.self_of_nhds
  rw [rate_congr v (tab.mono fun _ h=>h.2),rate_congr m (tab.mono fun _ h=>h.1)] at C
  simp only [pow_two] at C
  simp (disch:=fun_prop) only [rate_sub,rate_add,rate_mul,rate_neg,rate_const] at C
  obtain ⟨mk,vb,mb⟩:=laws.self_of_nhds
  rw [tab.self_of_nhds.1,tab.self_of_nhds.2,mk,vb,mb] at C
  dsimp only [Z] at C
  have sq : (Z p+K p*B p)^2+(K p)^2=0 :=by dsimp only [Z];linear_combination -C/8
  have k : K p=0:=by nlinarith [sq_nonneg (Z p+K p*B p),sq_nonneg (K p)]
  exact ⟨k,by simpa [k] using sq⟩
end
end Ericksen.Repeated
