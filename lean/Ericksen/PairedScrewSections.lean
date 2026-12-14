import Ericksen.ScrewSectionTwist

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Phase
noncomputable section

/-- Existence of a measured off-axis cylindrical section. Only actual C²
coordinate functions, a nonzero angular rate, positive radius, and the full
Gram agreement enter. Neither a Hessian identity nor a twist value is an input. -/
def hasScrewSection (E F b Q : P → ℝ) (p : P) : Prop :=
  ∃ (r θ h : P → ℝ) (ω τ : ℝ), ContDiffAt ℝ 2 r p ∧ ContDiffAt ℝ 2 θ p ∧ ContDiffAt ℝ 2 h p ∧
    ω≠0 ∧ 0<r p ∧ ∀ᶠ y in 𝓝 p,screwSectionGram r θ h ω τ y=leafSectionGram (E y) (F y) (b y) (Q y)

/-- One actual cylindrical measurement yields the physically calibrated
Hessian on a whole neighborhood with normalized volume. -/
theorem local_section_hessian {E F b Q : P → ℝ} {p : P} (sectionData : hasScrewSection E F b Q p)
    (sb : ContDiffAt ℝ 2 b p) (sq : ContDiffAt ℝ 2 Q p) (bp : 0<b p)
    (volume : ∀ᶠ y in 𝓝 p, E y*F y*b y^2=1) :
    ∀ᶠ y in 𝓝 p,orthogonalOrbitHessian E F b y ((b y^4*partial₂ 1 Q y)^2/(4*b y^3)) := by
  obtain ⟨r,θ,h,ω,τ,sr,st,sh,ho,rp,gram⟩:=sectionData
  filter_upwards [sr.eventually (by norm_num),st.eventually (by norm_num),sh.eventually (by norm_num),
    sb.eventually (by norm_num),sq.eventually (by norm_num),volume,sb.continuousAt.eventually (lt_mem_nhds bp),
    sr.continuousAt.eventually (lt_mem_nhds rp),eventually_eventually_nhds.mpr gram]
    with y rr tr ht bb qq vol bypos ry loc
  have e0 : E y≠0 := by intro e;rw [e,zero_mul,zero_mul] at vol;exact zero_ne_one vol
  have f0 : F y≠0 := by intro e;rw [e,mul_zero,zero_mul] at vol;exact zero_ne_one vol
  exact section_measured_orbit_hessian rr tr ht (bb.differentiableAt (by norm_num))
    (qq.differentiableAt (by norm_num)) ho ry bypos e0 f0 vol loc

/-- Two measured full section metrics in Appendix E force the locally
constant weight B⁴Qₓ to vanish. No prior Hessian, handedness, pitch matching,
quotient labels, or pressure-work calibration is supplied. -/
theorem paired_screw_sections_exclude {u v Q : P → ℝ} {p : P} {d₁ d₂ d₃ G : ℝ}
    (su : ContDiffAt ℝ 2 u p) (sv : ContDiffAt ℝ 2 v p) (sq : ContDiffAt ℝ 2 Q p)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1)
    (weight : ∀ᶠ y in 𝓝 p,Real.exp (v y)^4*partial₂ 1 Q y=G) :
    let E := fun w => Real.exp (2*u w)
    let F := fun w => Real.exp (-(2*u w+2*v w))
    let b := fun w => Real.exp (v w)
    hasScrewSection E F b Q p →
    hasScrewSection (fun w => d₃*E w) (fun w => d₁*F w) (fun w => Real.sqrt d₂*b w) Q p → G=0 := by
  intro E F b src tgt
  have vol (y : P) : E y*F y*b y^2=1 := by
    dsimp only [E,F,b];rw [Real.exp_neg,Real.exp_add,show 2*v y = v y+v y by ring,Real.exp_add]
    field_simp [pow_two]
  have vhat (y : P) : d₃*E y*(d₁*F y)*(Real.sqrt d₂*b y)^2=1 := by
    rw [mul_pow,Real.sq_sqrt p₂.le]
    calc
      _ = (d₃*d₁*d₂)*(E y*F y*b y^2) := by ring
      _ = 1 := by rw [unit,vol,mul_one]
  have srcLaw:=local_section_hessian src sv.exp sq (Real.exp_pos _) (.of_forall vol)
  have tgtLaw:=local_section_hessian tgt (contDiffAt_const.mul sv.exp) sq
    (mul_pos (Real.sqrt_pos.2 p₂) (Real.exp_pos _)) (.of_forall vhat)
  apply matched_screw_lengths_exclude_shear su sv p₁ p₂ p₃ d₂₁ d₂₃ d₃₁ unit
  filter_upwards [srcLaw,tgtLaw,weight] with y h₁ h₂ g
  change b y^4*partial₂ 1 Q y=G at g
  have scaled : (Real.sqrt d₂*b y)^4*partial₂ 1 Q y=d₂^2*G := by
    rw [←g,mul_pow,show Real.sqrt d₂^4=(Real.sqrt d₂^2)^2 by ring,Real.sq_sqrt p₂.le];ring
  rw [g] at h₁;rw [scaled] at h₂
  exact ⟨h₁,h₂⟩

end
end Ericksen.OneTwist
