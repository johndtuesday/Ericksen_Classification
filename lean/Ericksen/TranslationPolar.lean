import Ericksen.NonzeroMeasuredTilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt
open scoped ContDiff

private theorem ratio_polar {n : WithTop ℕ∞} (a b : V → ℝ) (o : V)
    (sm : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ n a x ∧ ContDiffAt ℝ n b x) (nonzero : a o≠0) :
    ∃ θ τ : V → ℝ,τ o≠0 ∧ ∀ᶠ x in 𝓝 o,ContDiffAt ℝ n θ x ∧ ContDiffAt ℝ n τ x ∧
      a x=τ x*Real.cos (θ x) ∧ b x=τ x*Real.sin (θ x) := by
  let θ := fun x => Real.arctan (b x/a x)
  let τ := fun x => a x/Real.cos (θ x)
  have pos (x : V) : 0<Real.cos (θ x) := Real.cos_arctan_pos _
  refine ⟨θ,τ,div_ne_zero nonzero (pos o).ne',?_⟩
  filter_upwards [sm,sm.self_of_nhds.1.continuousAt.eventually_ne nonzero] with x h nz
  have angle : ContDiffAt ℝ n θ x := Real.contDiff_arctan.contDiffAt.comp x (h.2.div h.1 nz)
  refine ⟨angle,h.1.div angle.cos (pos x).ne',(div_mul_cancel₀ _ (pos x).ne').symm,?_⟩
  have e : Real.sin (θ x)/Real.cos (θ x)=b x/a x := (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  change b x=a x / Real.cos (θ x) * Real.sin (θ x)
  field_simp [nz,(pos x).ne'] at e ⊢
  linarith

/-- A nonzero smooth planar pair has a smooth signed magnitude and local
angle on an open neighborhood, including on either Cartesian coordinate axis. -/
theorem local_polar_of_order {n : WithTop ℕ∞} (a b : V → ℝ) (o : V)
    (sm : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ n a x ∧ ContDiffAt ℝ n b x) (nz : a o≠0 ∨ b o≠0) :
    ∃ θ τ : V → ℝ,τ o≠0 ∧ ∀ᶠ x in 𝓝 o,ContDiffAt ℝ n θ x ∧ ContDiffAt ℝ n τ x ∧
      a x=τ x*Real.cos (θ x) ∧ b x=τ x*Real.sin (θ x) := by
  rcases nz with h | h
  · exact ratio_polar a b o sm h
  · obtain ⟨θ,τ,nt,law⟩ := ratio_polar b a o (sm.mono fun _ e => e.symm) h
    refine ⟨fun x => Real.pi/2-θ x,τ,nt,?_⟩
    filter_upwards [law] with x e
    exact ⟨contDiffAt_const.sub e.1,e.2.1,by simpa [Real.cos_pi_div_two_sub] using e.2.2.2,
      by simpa [Real.sin_pi_div_two_sub] using e.2.2.1⟩

/-- A nonzero smooth planar pair has a smooth signed magnitude and local
angle on an open neighborhood, including on either Cartesian coordinate axis. -/
theorem local_polar (a b : V → ℝ) (o : V)
    (sm : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ 2 a x ∧ ContDiffAt ℝ 2 b x) (nz : a o≠0 ∨ b o≠0) :
    ∃ θ τ : V → ℝ,τ o≠0 ∧ ∀ᶠ x in 𝓝 o,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x ∧
      a x=τ x*Real.cos (θ x) ∧ b x=τ x*Real.sin (θ x) := local_polar_of_order a b o sm nz

/-- Extract the signed polar measurements from the actual placed shear
under the sole geometric condition of nonprincipality at the mark. -/
theorem physical_polar (c : Chart) (v : V) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (nonprincipal : ¬principalSource c c.base.coords (basisVector 2)) :
    ∃ θ τ : V → ℝ,τ c.base.coords≠0 ∧
      (∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x) ∧
      ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w := by
  let f := placed c; let o := c.base.coords; let ψ := normalizedShear c v
  let F := translationShear f (basisVector 2) v; let k := dot v v
  let a := fun x => fderiv ℝ ψ x (basisVector 0); let b := fun x => fderiv ℝ ψ x (basisVector 1)
  have src : ∀ᶠ x in 𝓝 o,x∈c.source := c.openSource.mem_nhds c.hasBase
  have sf (x) (hx : x∈c.source) : ContDiffAt ℝ 3 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have sF (x) (hx : x∈c.source) : ContDiffAt ℝ 3 F x :=
    ((axisForm v).contDiff.contDiffAt.comp x (sf x hx)).sub (contDiffAt_const.mul (axisForm _).contDiff.contDiffAt)
  have ss (x) (hx : x∈c.source) : ContDiffAt ℝ 3 ψ x := contDiffAt_const.mul (sF x hx)
  have sm := src.mono fun x hx => And.intro
    (((ss x hx).fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := basisVector (n := 3) 0)))
    (((ss x hx).fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := basisVector (n := 3) 1)))
  have nu : (basisVector 2 : V)≠0 := by intro e; have bad := congrFun e 2; simp [basisVector] at bad
  have ax : ∀ᶠ x in 𝓝 o,fderiv ℝ ψ x (basisVector 2)=0 := by
    filter_upwards [src,push] with x hx eq
    have e := (shear_principal_iff f ((sf x hx).differentiableAt (by norm_num)) nu eq).1
    change fderiv ℝ (fun y => k⁻¹*F y) x (basisVector 2)=0
    rw [fderiv_const_mul ((sF x hx).differentiableAt (by norm_num)),ContinuousLinearMap.smul_apply]
    change k⁻¹*fderiv ℝ F x (basisVector 2)=0; rw [e,mul_zero]
  have nz : a o≠0 ∨ b o≠0 := by
    by_contra! both
    apply nonprincipal
    apply (shear_zero_iff_principal c c.hasBase nu push.self_of_nhds).1
    have all (i : Fin 3) : fderiv ℝ ψ o (basisVector i)=0 := by fin_cases i; exact both.1; exact both.2; exact ax.self_of_nhds
    ext w
    rw [← basis_sum w,map_sum]
    apply Finset.sum_eq_zero; intro i _
    have hi := all i
    change fderiv ℝ (fun y => k⁻¹*F y) o (basisVector i)=0 at hi
    rw [fderiv_const_mul ((sF o c.hasBase).differentiableAt (by norm_num)),ContinuousLinearMap.smul_apply] at hi
    have z := (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hv)
    change fderiv ℝ F o (w i • basisVector i)=0
    rw [map_smul,z,smul_zero]
  obtain ⟨θ,τ,nt,measure⟩ := local_polar a b o sm nz
  refine ⟨θ,τ,nt,measure.mono fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  filter_upwards [measure,ax] with x eq z
  intro w
  have terms : fderiv ℝ ψ x w=∑ i : Fin 3,w i*fderiv ℝ ψ x (basisVector i) := by
    conv_lhs => rw [← basis_sum w,map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [terms,Fin.sum_univ_three,z,show fderiv ℝ ψ x (basisVector 0)=_ from eq.2.2.1,
    show fderiv ℝ ψ x (basisVector 1)=_ from eq.2.2.2]
  simp [Tilt.normal,dot,Fin.sum_univ_three]; ring

/-- The nonprincipal-translation lemma for a placement with the source
translation aligned with its third axis. No polar data are inputs. -/
theorem aligned_nonprincipal_affine (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ) (hv : dot v v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (nonprincipal : ¬principalSource c c.base.coords (basisVector 2)) : affinePositive c := by
  obtain ⟨θ,τ,nz,smooth,measure⟩ := physical_polar c v hv push nonprincipal
  exact nonzero_measured_tilt_affine c inc v L B θ τ hv push fixed smooth measure nz

end
end Ericksen.OrbitPair
