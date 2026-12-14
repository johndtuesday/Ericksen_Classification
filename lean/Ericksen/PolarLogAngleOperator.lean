import Ericksen.PolarLogDifferential
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix
open scoped ContDiff
open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent
open private Ericksen.Plane.planar_smooth from Ericksen.TangentSections

/-- The physical Cartesian point with log radius and lifted azimuth at fixed signed height. -/
def poleHeightMap (h : ℝ) (p : P) : V := ![0,0,h]+sliceMap (planar 1 0 p)

/-- The fixed-height map agrees exactly with the developed log-cylinder position. -/
theorem pole_height_position (h : ℝ) (p : P) :
    poleHeightMap h p=tubeLogPosition ![p 0,p 1,h] := by
  ext a;fin_cases a <;> simp [poleHeightMap,planar,sliceMap,tubeLogPosition,cyl]

/-- A smooth physical coordinate chart on each unwrapped horizontal plane. -/
theorem pole_height_smooth (h : ℝ) : ContDiff ℝ ∞ (poleHeightMap h) :=
  contDiff_const.add (sliceMap.contDiff.comp (Ericksen.Plane.planar_smooth 1 0))

/-- One log derivative of a Cartesian field gains the physical radius and
the positive angular phase. Both Cartesian inputs are true partials. -/
theorem pole_log_cartesian_first (h : ℝ) {F : V → ℂ} {p : P} (hf : DifferentiableAt ℝ F (poleHeightMap h p)) :
    poleLogD (F ∘ poleHeightMap h) p=poleLogFactor 1 1 p*poleHorizontalD F (poleHeightMap h p) := by
  let J := fderiv ℝ F (poleHeightMap h p)
  let r := Real.exp (p 0)
  let c := Real.cos (p 1)
  let s := Real.sin (p 1)
  have dp := (Ericksen.Phase.planar_deriv 1 0 p).1.hasFDerivAt
  have dx := (sliceMap.hasFDerivAt.comp p dp).const_add (![0,0,h]:V)
  change HasFDerivAt (poleHeightMap h) _ p at dx
  have read (a : Fin 2) : dir (basisVector a) (F ∘ poleHeightMap h) p =
      J (sliceMap (r • planarColumn 1 0 p a)) := by
    rw [dir,(hf.hasFDerivAt.comp p dx).fderiv,ContinuousLinearMap.comp_apply]
    change J (sliceMap (dir (basisVector a) (planar 1 0) p))=_
    rw [(Ericksen.Phase.planar_deriv 1 0 p).2]
  have col0 : sliceMap (r • planarColumn 1 0 p 0)=(r*c) • basisVector 0 + (r*s) • basisVector 1 := by
    ext a;fin_cases a <;> simp [planarColumn,basisVector,sliceMap,c,s]
  have col1 : sliceMap (r • planarColumn 1 0 p 1)= -(r*s) • basisVector 0 + (r*c) • basisVector 1 := by
    ext a;fin_cases a <;> simp [planarColumn,basisVector,sliceMap,c,s]
  have rot : poleLogFactor 1 1 p=(r:ℂ)*((c:ℂ)+Complex.I*(s:ℂ)) := by
    simp only [poleLogFactor,Complex.ofReal_one,one_mul,mul_one,Complex.exp_add]
    rw [mul_comm Complex.I,Complex.exp_mul_I,←Complex.ofReal_exp,←Complex.ofReal_cos,←Complex.ofReal_sin]
    dsimp [r,c,s];ring
  change dir _ _ _ - Complex.I*dir _ _ _ = poleLogFactor 1 1 p*(J _-Complex.I*J _)
  rw [read,read,col0,col1,rot,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf; simp [Complex.I_sq];ring

/-- A twice differentiable Cartesian field has a differentiable first horizontal complex derivative. -/
theorem pole_cartesian_D_regular {F : V → ℂ} {x : V} (h : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (poleHorizontalD F) x := by
  have d (j : Fin 3) : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y (basisVector j)) x :=
    (h.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  exact (d 0).sub (contDiffAt_const.mul (d 1))

/-- Undoing the doubled angle converts D+2 exactly into the first Cartesian
derivative times the radial factor with angular frequency minus one. -/
theorem pole_rotating_first (h : ℝ) {F : V → ℂ} {p : P} (hf : DifferentiableAt ℝ F (poleHeightMap h p)) :
    let U := fun y => poleLogFactor 0 (-2) y * F (poleHeightMap h y)
    poleLogD U p+2*U p=poleLogFactor 1 (-1) p * poleHorizontalD F (poleHeightMap h p) := by
  intro U
  have chain := pole_log_cartesian_first h hf
  change poleLogD (fun y => poleLogFactor 0 (-2) y*(F ∘ poleHeightMap h) y) p+_=_
  rw [pole_logD_mul ((pole_log_factor_smooth ..).differentiable (by simp) p)
    (hf.comp p ((pole_height_smooth h).differentiable (by simp) p)),pole_log_factor_derivative,chain]
  have factors := pole_log_factor_mul 0 (-2) 1 1 p
  norm_num at factors
  simp only [U,Function.comp_apply,zero_add,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [←factors];ring

/-- Exact log-plane operator identity for any twice real-differentiable
complex physical field. The two first-order terms cancel, giving r² times
the horizontal Cartesian second derivative, without an angular remainder. -/
theorem pole_rotating_second (h : ℝ) {F : V → ℂ} {p : P} (hf : ContDiffAt ℝ 2 F (poleHeightMap h p)) :
    poleLogForcing (fun y => poleLogFactor 0 (-2) y * F (poleHeightMap h y)) p =
      (Real.exp (2*p 0):ℂ)*poleHorizontalD (poleHorizontalD F) (poleHeightMap h p) := by
  let G := poleHorizontalD F
  have dg : DifferentiableAt ℝ G (poleHeightMap h p) := (pole_cartesian_D_regular hf).differentiableAt le_rfl
  have eq := ((pole_height_smooth h).continuous.continuousAt.tendsto.eventually (hf.eventually (by decide))).mono
    fun y hy => pole_rotating_first h (hy.differentiableAt (by decide))
  rw [poleLogForcing,(pole_logD_congr eq).self_of_nhds]
  change poleLogD (fun y => poleLogFactor 1 (-1) y * (G ∘ poleHeightMap h) y) p=_
  rw [pole_logD_mul ((pole_log_factor_smooth ..).differentiable (by simp) p)
    (dg.comp p ((pole_height_smooth h).differentiable (by simp) p)),pole_log_factor_derivative,pole_log_cartesian_first h dg]
  norm_num only [add_neg_cancel,Complex.ofReal_zero,zero_mul,zero_add]
  rw [←mul_assoc,pole_log_factor_mul]
  congr 1
  norm_num [poleLogFactor,Complex.ofReal_exp]
end
end Ericksen.Plane.Dilation
