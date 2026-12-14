import Ericksen.MeasuredTilt
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

namespace SpectralEnd
def minorD (b : SpectralEnd) (z : ℝ) := b.k+b.C₀/(b.k*z^2)
def minorA (b : SpectralEnd) (z : ℝ) := b.E-b.k*z^2-b.minorD z
def mixedSquare (b : SpectralEnd) (z : ℝ) := b.minorA z*b.minorD z-b.k⁻¹
def signedProfiles (b : SpectralEnd) (σ : ℝ) : Profiles :=
  ⟨b.minorA,fun z => σ*Real.sqrt (b.mixedSquare z),b.minorD,b.k,0,0⟩

private theorem regular_entries (b : SpectralEnd) {z : ℝ} (nz : z≠0) (nk : b.k≠0) :
    ContDiffAt ℝ 2 b.minorD z ∧ ContDiffAt ℝ 2 b.minorA z ∧ ContDiffAt ℝ 2 b.mixedSquare z := by
  have D : ContDiffAt ℝ 2 b.minorD z := contDiffAt_const.add
    (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (mul_ne_zero nk (pow_ne_zero _ nz)))
  have A : ContDiffAt ℝ 2 b.minorA z := (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub D
  exact ⟨D,A,(A.mul D).sub contDiffAt_const⟩

theorem signed_branch (b : SpectralEnd) (σ : ℝ) (sign : σ^2=1) {z : ℝ} (hk : b.k≠0)
    (nz : z≠0) (positive : 0<b.mixedSquare z) (turn : deriv b.mixedSquare z≠0) :
    ∃ I : Set ℝ,z∈I ∧ SpectralBranch (b.signedProfiles σ) b I := by
  let s := b.signedProfiles σ
  have reg := (b.regular_entries nz hk).2.2
  have cd : ContinuousAt (deriv b.mixedSquare) z :=
    ((reg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))).continuousAt
  have near := (continuousAt_id.eventually_ne nz).and ((reg.continuousAt.eventually (Ioi_mem_nhds positive)).and (cd.eventually_ne turn))
  obtain ⟨I,sub,op,mark⟩ := mem_nhds_iff.mp near
  have σn : σ≠0 := by intro h; simp [h] at sign
  refine ⟨I,mark,op,hk,?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro w hw
    obtain ⟨wn,p,d⟩ := sub hw
    change w≠0 at wn
    change 0<b.mixedSquare w at p
    obtain ⟨D,A,M⟩ := b.regular_entries wn hk
    have mh := ((M.differentiableAt (by norm_num)).hasDerivAt.sqrt p.ne').const_mul σ
    refine ⟨wn,?_,A,contDiffAt_const.mul (M.sqrt p.ne'),D⟩
    change deriv (fun z => σ*Real.sqrt (b.mixedSquare z)) w≠0
    rw [mh.deriv]; exact mul_ne_zero σn (div_ne_zero d (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr p).ne'))
  · intro w hw
    change (σ*Real.sqrt (b.mixedSquare w))^2=b.mixedSquare w
    rw [mul_pow,sign,one_mul,Real.sq_sqrt (le_of_lt (sub hw).2.1)]

end SpectralEnd

theorem measured_spectral_germ (C : V → Mat) (θ τ : V → ℝ) (o : V) (k L B : ℝ)
    (hk : k≠0) (nz : τ o≠0) (dc : ContinuousAt C o) (dθ : ContinuousAt θ o) (dτ : ContinuousAt τ o)
    (measure : ∀ᶠ x in 𝓝 o,(C x).transpose=C x ∧ (C x).mulVec (axial x)=k • axialFormField θ τ x ∧
        (C x).det=1 ∧ tracePair (C x)=![L,B])
    (mixed : measuredBlock C θ o 0 1≠0)
    (turn : let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩; deriv b.mixedSquare (τ o)≠0) :
    let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩
    ∃ σ : ℝ,∃ I : Set ℝ,τ o∈I ∧ SpectralBranch (b.signedProfiles σ) b I ∧
      C =ᶠ[𝓝 o] materialMetric (b.signedProfiles σ) θ τ := by
  let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩
  let T := measuredBlock C θ
  let σ : ℝ := if 0<T o 0 1 then 1 else -1
  have sig : σ^2=1 := by dsimp [σ]; split <;> norm_num
  have rec : ∀ᶠ x in 𝓝 o,T x 1 1=b.minorD (τ x) ∧ T x 0 0-k*(τ x)^2=b.minorA (τ x) ∧ (T x 0 1)^2=b.mixedSquare (τ x) := by
    filter_upwards [measure,dτ.eventually_ne nz] with x hx hn
    obtain ⟨d,a,m⟩ := measured_spectral_entries C θ τ k L B hk hn hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    change T x 1 1=b.minorD (τ x) at d
    change T x 0 0-k*(τ x)^2=(L-k)-k*(τ x)^2-T x 1 1 at a
    change (T x 0 1)^2=(T x 0 0-k*(τ x)^2)*T x 1 1-k⁻¹ at m
    rw [d] at a m
    change T x 0 0-k*(τ x)^2=b.minorA (τ x) at a
    rw [a] at m; exact ⟨d,a,m⟩
  have positive : 0<b.mixedSquare (τ o) := by rw [← rec.self_of_nhds.2.2]; exact sq_pos_of_ne_zero mixed
  obtain ⟨I,mem,branch⟩ := b.signed_branch σ sig hk nz positive turn
  have cn : ContinuousAt (axisMatrix θ) o := by
    apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro j
    change ContinuousAt (fun y => axes θ j y i) o
    fin_cases j <;> fin_cases i <;> simp only [axes,normal,tangent,axial,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Fin.isValue,Fin.reduceFinMk] <;> fun_prop
  have transpose : Continuous (fun A : Mat => A.transpose) := continuous_id.matrix_transpose
  have ct : ContinuousAt T o := ((transpose.continuousAt.comp cn).mul dc).mul cn
  have cm : ContinuousAt (fun x => T x 0 1) o := (continuous_apply 1).continuousAt.comp ((continuous_apply 0).continuousAt.comp ct)
  have sign : ∀ᶠ x in 𝓝 o,T x 0 1=σ*|T x 0 1| := by
    dsimp only [σ]; split_ifs with pos
    · filter_upwards [cm.eventually (Ioi_mem_nhds pos)] with x p; simp [abs_of_pos p]
    · have neg : T o 0 1<0 := lt_of_le_of_ne (le_of_not_gt pos) mixed
      filter_upwards [cm.eventually (Iio_mem_nhds neg)] with x n; simp [abs_of_neg n]
  refine ⟨σ,I,mem,branch,?_⟩
  filter_upwards [measure,rec,sign] with x hx e hs
  let R := axisMatrix θ x
  have sq : T x 0 1=(b.signedProfiles σ).M (τ x) := by change _=σ*Real.sqrt _; rw [← e.2.2,Real.sqrt_sq_eq_abs]; exact hs
  have fa : T x 0 0=(b.signedProfiles σ).A (τ x)+k*(τ x)^2 := by change _=b.minorA (τ x)+_; linarith [e.2.1]
  have mat := measured_normal_form C θ τ k hx.1 hx.2.1
  change T x=borderedMetric (T x 0 0) (T x 0 1) (T x 1 1) _ _ at mat
  have pull : T x=pullbackProfile (b.signedProfiles σ) (τ x) := mat.trans (by rw [fa,sq,e.1]; rfl)
  have qt : R*R.transpose=1 := mul_eq_one_comm.mp (axisMatrix_unit θ x)
  have undo : BlockStress.conjugate R (T x)=C x := by
    change R*(R.transpose*C x*R)*R.transpose=C x
    simp only [Matrix.mul_assoc,qt,mul_one]; rw [← Matrix.mul_assoc,qt,one_mul]
  rw [← undo,pull]
  ext i j
  simp [materialMetric,BlockStress.conjugate,pullbackProfile,R,axisMatrix,Matrix.mul_apply,Fin.sum_univ_three,
    horizontalMetric,tensor,axes,axialFormField,Pi.add_apply,Pi.smul_apply]; ring

end
end Ericksen.Tilt
