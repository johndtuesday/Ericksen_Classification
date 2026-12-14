import Ericksen.GlobalShellGradient

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- The first multiplier flux is C¹ for a C² scalar off the poles. -/
theorem shell_first_flux_regular (v : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ)
    (reg : ContDiffAt ℝ 2 (Function.uncurry v) z) (ns : Real.sin z.1≠0) :
    ContDiffAt ℝ 1 (shellCurrents v ω) z := by
  let F:=Function.uncurry v
  have s : ContDiffAt ℝ 1 (fun y : ℝ × ℝ=>Real.sin y.1) z:=(Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have a:=((s.pow 2).inv (pow_ne_zero 2 ns)).add (contDiffAt_const (c:=ω^2))
  have gr:=reg.fderiv_right (m:=1) (by decide)
  have t:=gr.clm_apply (contDiffAt_const (c:=((1,0) : ℝ × ℝ)))
  have p:=gr.clm_apply (contDiffAt_const (c:=((0,1) : ℝ × ℝ)))
  have f : ContDiffAt ℝ 1 F z:=reg.of_le (by decide)
  exact ((s.mul t).mul p).prodMk ((contDiffAt_const.mul s).mul ((((contDiffAt_const.mul (f.pow 2)).sub (t.pow 2))).add (a.mul (p.pow 2))))

/-- The angular square density is bounded by the principal energy, and
both first-multiplier fluxes are bounded by mass and energy with their
exact polar weights. These estimates require no pointwise gradient bound. -/
theorem shell_energy_flux_bounds (v : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ) (hz : z∈shellStrip)
    (reg : DifferentiableAt ℝ (Function.uncurry v) z) :
    let S:=Real.sin z.1;let E:=shellGradientEnergy v ω z;let M:=S*v z.1 z.2^2;let J:=shellCurrents v ω z
    0≤shellSquare v z ∧ shellSquare v z≤E ∧ |J.1|≤S*E ∧ |J.2|≤3*M+E := by
  intro S E M J
  let T:=shellT v z.1 z.2;let P:=shellP v z.1 z.2;let A:=shellA ω z.1
  have hs : 0<S:=Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2
  have s1 : S≤1:=Real.sin_le_one _
  have ai : (S^2)⁻¹≤A:=le_add_of_nonneg_right (sq_nonneg ω)
  have one : 1≤(S^2)⁻¹:= (one_le_inv₀ (sq_pos_of_pos hs)).mpr (by simpa only [one_pow] using pow_le_pow_left₀ hs.le s1 2)
  have a1:=one.trans ai
  have ap : 0≤A*P^2:=mul_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨t,p⟩:=shell_coordinate_slopes v z reg
  dsimp only [J,shellCurrents];rw [t,p]
  change 0≤S*P^2 ∧ S*P^2≤S*(T^2+A*P^2) ∧ |S*T*P|≤S*(S*(T^2+A*P^2)) ∧ |1/2*S*(6*v z.1 z.2^2-T^2+A*P^2)|≤3*(S*v z.1 z.2^2)+S*(T^2+A*P^2)
  refine ⟨mul_nonneg hs.le (sq_nonneg _),mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sq_nonneg P),sq_nonneg T]) hs.le,?_,?_⟩
  · rw [abs_mul,abs_mul,abs_of_pos hs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have read : |T| * (|P|/S)≤T^2+A*P^2:=by
      have b:=sq_nonneg (|T|-|P|/S)
      have c:=sq_nonneg (|P|/S)
      have g:=mul_le_mul_of_nonneg_right ai (sq_nonneg P)
      rw [div_pow,sq_abs] at c
      have rat : (|P|/S)^2=(S^2)⁻¹*P^2:=by rw [div_pow,sq_abs];ring
      nlinarith only [b,g,rat,sq_abs T,sq_nonneg T,ap]
    have k:=mul_le_mul_of_nonneg_left read hs.le
    field_simp [hs.ne'] at k ⊢
    nlinarith only [read, k]
  · rw [abs_le];constructor <;>
      nlinarith only [mul_nonneg hs.le ap,mul_nonneg hs.le (sq_nonneg T),mul_nonneg hs.le (sq_nonneg (v z.1 z.2))]

/-- Weighting a C¹ two-component current by a C¹ scalar differentiates
both factors, once in each of the two coordinate directions. -/
theorem shell_weight_div (η : ℝ → ℝ → ℝ) (J : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ)
    (er : DifferentiableAt ℝ (Function.uncurry η) z) (jr : DifferentiableAt ℝ J z) :
    shellDiv (fun y=>η y.1 y.2 • J y) z=η z.1 z.2*shellDiv J z+
      shellT η z.1 z.2*(J z).1+shellP η z.1 z.2*(J z).2 := by
  obtain ⟨t,p⟩:=shell_coordinate_slopes η z er
  unfold shellDiv
  change fderiv ℝ (fun y=>Function.uncurry η y*(J y).1) z (1,0)+fderiv ℝ (fun y=>Function.uncurry η y*(J y).2) z (0,1)=_
  rw [(er.hasFDerivAt.mul jr.fst.hasFDerivAt).fderiv,(er.hasFDerivAt.mul jr.snd.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,t,p,Function.uncurry_apply_pair]
  dsimp only [shellT,shellP,Function.uncurry];ring

/-- The reciprocal-width cutoffs converge to one, and both of their
angular derivatives converge to zero at every fixed point of the open strip. -/
theorem shell_cutoff_limits (z : ℝ × ℝ) (hz : z∈shellStrip) :
    let L:=fun n : ℕ=>(n:ℝ)+1;let η:=fun n=>shellCutoff (1/L n) (L n)
    Tendsto (fun n=>η n z.1 z.2) atTop (𝓝 1) ∧ Tendsto (fun n=>shellT (η n) z.1 z.2) atTop (𝓝 0) ∧
      Tendsto (fun n=>shellP (η n) z.1 z.2) atTop (𝓝 0) := by
  intro L η
  have ns:=(Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
  have inv : Tendsto (fun n=>1/L n) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have sn:=Real.continuous_sin.continuousAt.tendsto.comp inv
  have si : Tendsto (fun n=>Real.sin (1/L n)) atTop (𝓝 0):=by simpa [Function.comp_def] using sn
  have p : Tendsto (fun n=>z.2*(1/L n)) atTop (𝓝 (z.2*0)):=tendsto_const_nhds.mul inv
  have h:=((tendsto_const_nhds (x:=1)).sub (si.div_const (Real.sin z.1))).mul ((tendsto_const_nhds (x:=1)).sub (p.pow 2))
  have a:=((si.mul_const (Real.cos z.1)).div_const (Real.sin z.1^2)).mul ((tendsto_const_nhds (x:=1)).sub (p.pow 2))
  have b:=((tendsto_const_nhds (x:=1)).sub (si.div_const (Real.sin z.1))).mul ((inv.pow 2).const_mul (-2*z.2))
  refine ⟨by simpa [η,shellCutoff,div_eq_mul_inv] using h,?_,?_⟩
  · have eq (n : ℕ) := (shell_cutoff_jets (1/L n) (L n) z.1 z.2 ns).2.1
    simp only [η,eq];simpa [div_eq_mul_inv] using a
  · have eq (n : ℕ) := (shell_cutoff_jets (1/L n) (L n) z.1 z.2 ns).2.2
    simp only [η,eq];simpa [div_eq_mul_inv,inv_pow] using b
end
end Ericksen.Plane.Dilation
