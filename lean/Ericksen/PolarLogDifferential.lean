import Ericksen.MarkedPolarCartesianAngle
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame
open scoped ContDiff

/-- Complex log-plane derivative in log radius and unrestricted azimuth. -/
def poleLogD (F : P → ℂ) (p : P) :=
  dir (basisVector 0) F p - Complex.I * dir (basisVector 1) F p

/-- The twice-rotating line operator on the log plane. -/
def poleLogForcing (F : P → ℂ) := poleLogD (fun p => poleLogD F p + 2*F p)

/-- A radial power and an angular Fourier factor on the lifted plane.
The two exponents are arbitrary real numbers. -/
def poleLogFactor (a b : ℝ) (p : P) : ℂ :=
  Complex.exp ((a:ℂ)*(p 0:ℂ) + Complex.I*(b:ℂ)*(p 1:ℂ))

/-- Smoothness of the radial and angular factor on the entire lifted plane. -/
theorem pole_log_factor_smooth (a b : ℝ) : ContDiff ℝ ∞ (poleLogFactor a b) := by
  have C (j : Fin 2) : ContDiff ℝ ∞ (fun p : P => (p j:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj j : P →L[ℝ] ℝ).contDiff)
  exact ((contDiff_const.mul (C 0)).add (contDiff_const.mul (C 1))).cexp

/-- Multiplication of the radial and angular factors adds their respective rates. -/
theorem pole_log_factor_mul (a b c d : ℝ) (p : P) :
    poleLogFactor a b p*poleLogFactor c d p=poleLogFactor (a+c) (b+d) p := by
  unfold poleLogFactor;rw [←Complex.exp_add];congr 1;push_cast;ring

/-- The modulus of a factor is exactly its radial exponential. -/
theorem pole_log_factor_norm (a b : ℝ) (p : P) : ‖poleLogFactor a b p‖=Real.exp (a*p 0) := by
  simp [poleLogFactor,Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.mul_im]

/-- The log derivative of a radial-angular exponential multiplies it by
the sum of its radial power and its angular frequency. -/
theorem pole_log_factor_derivative (a b : ℝ) (p : P) :
    poleLogD (poleLogFactor a b) p=((a+b:ℝ):ℂ)*poleLogFactor a b p := by
  let C (j : Fin 2) : P →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have h := ((((C 0).hasFDerivAt (x:=p)).const_mul (a:ℂ)).add
    (((C 1).hasFDerivAt (x:=p)).const_mul (Complex.I*(b:ℂ)))).cexp
  change HasFDerivAt (poleLogFactor a b) _ p at h
  simp [poleLogD,dir,h.fderiv,C,basisVector,poleLogFactor,Complex.I_sq]
  ring_nf; simp [Complex.I_sq]

/-- The first log derivative has the complex product rule for two real-differentiable fields. -/
theorem pole_logD_mul {F G : P → ℂ} {p : P} (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G p) :
    poleLogD (fun y => F y*G y) p=poleLogD F p*G p+F p*poleLogD G p := by
  simp [poleLogD,dir,fderiv_mul hf hg];ring

/-- A translated log-plane germ has the same first reading at the translated point. -/
theorem pole_logD_translate {F : P → ℂ} (b p : P) (h : DifferentiableAt ℝ F (p+b)) :
    poleLogD (fun y => F (y+b)) p = poleLogD F (p+b) := by
  have d := h.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const b)
  change HasFDerivAt (fun y => F (y+b)) _ p at d
  simp [poleLogD,dir,d.fderiv]

/-- A local equality suffices to identify the first log derivative throughout a germ. -/
theorem pole_logD_congr {F G : P → ℂ} {p : P} (h : F =ᶠ[𝓝 p] G) :
    poleLogD F =ᶠ[𝓝 p] poleLogD G := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [poleLogD,dir,hy.fderiv_eq]

/-- Twice real-differentiable data give a differentiable complex first log derivative. -/
theorem pole_logD_regular {F : P → ℂ} {p : P} (h : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 1 (poleLogD F) p := by
  have d (a : Fin 2) : ContDiffAt ℝ 1 (dir (basisVector a) F) p :=
    (h.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  exact (d 0).sub (contDiffAt_const.mul (d 1))

/-- The full forced operator is local, including its second derivative. -/
theorem pole_log_forcing_congr {F G : P → ℂ} {p : P} (h : F =ᶠ[𝓝 p] G) :
    poleLogForcing F p=poleLogForcing G p := by
  exact (pole_logD_congr ((pole_logD_congr h).add (Filter.EventuallyEq.rfl.mul h))).self_of_nhds

/-- Both log derivatives commute with a fixed translation of radius and
azimuth. The translation can be chosen separately for each mark. -/
theorem pole_log_forcing_translate {F : P → ℂ} (b p : P) (h : ContDiffAt ℝ 2 F (p+b)) :
    poleLogForcing (fun y => F (y+b)) p=poleLogForcing F (p+b) := by
  have ct : ContinuousAt (fun y : P => y+b) p := continuousAt_id.add continuousAt_const
  have eq : (fun y => poleLogD (fun z => F (z+b)) y + 2*F (y+b)) =ᶠ[𝓝 p]
      fun y => poleLogD F (y+b)+2*F (y+b) := by
    filter_upwards [ct.tendsto.eventually (h.eventually (by decide))] with y hy
    rw [pole_logD_translate _ _ (hy.differentiableAt (by decide))]
  exact (pole_logD_congr eq).self_of_nhds.trans (pole_logD_translate (F:=fun y => poleLogD F y+2*F y) b p
    (((pole_logD_regular h).differentiableAt le_rfl).add ((differentiableAt_const (2:ℂ)).mul (h.differentiableAt (by decide)))))
end
end Ericksen.Plane.Dilation
