import Ericksen.PolarSlabDirectorData
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Squaring one signed local reading gives its horizontal trace times the
doubled angle, including at a vanishing horizontal projection. -/
theorem pole_signed_dyad_identity (A : V → V) (h : ℝ) (y : P) :
    poleSignedReading A h y*poleSignedReading A h y =
      (horizontalLengthSq (A (poleHeightMap h y)):ℂ)*(poleLogFactor 0 (-2) y*horizontalLineAngle A (poleHeightMap h y)) := by
  let z:=poleHorizontalNumber (A (poleHeightMap h y))
  let H:=horizontalLengthSq (A (poleHeightMap h y))
  have normz : ‖z^2‖=H:=pole_horizontal_square_norm _
  have id : (H:ℂ)*(z^2/(H:ℂ))=z^2 := by
    by_cases zero : H=0
    · rw [norm_eq_zero.mp (normz.trans zero)];simp
    · field_simp [Complex.ofReal_ne_zero.mpr zero]
  simp only [poleSignedReading,pole_horizontal_clm_apply,pole_single_spin,←pole_undo_spin_sq]
  change _=(H:ℂ)*((poleUndoSpin (y 1))^2*(z^2/(H:ℂ)))
  calc
    _ = (poleUndoSpin (y 1))^2*z^2 := by dsimp [z];ring
    _ = _ := by linear_combination -(poleUndoSpin (y 1))^2*id

/-- The dyad identity holds on a neighborhood in one actual based chart,
with the globally tracked unwrapped angle on its right side. -/
theorem pole_signed_dyad_germ {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (h : ℝ) (j : Fin 3) (p : P) :
    let f:=g.frame ![p 0,p 1,h]
    let A:=poleDirector f j
    let Z:=poleSignedReading A h
    let a (y : P) : ℂ:=A (poleHeightMap h y) 2
    (fun y => Z y*Z y) =ᶠ[𝓝 p] fun y => (1-a y*a y)*poleFixedAngle g h j y := by
  intro f A Z a
  have mk : f.chart.base.coords=poleHeightMap h p := (g.mark _).trans (pole_height_position h p).symm
  have split:=pole_director_split_germ pos inj f j
  rw [mk] at split
  filter_upwards [((pole_height_smooth h).continuous.continuousAt.tendsto.eventually split),
    pole_height_angle_germ g pos inj j h p] with y sy angle
  rw [pole_fixed_is_lifted,angle]
  have den : (horizontalLengthSq (A (poleHeightMap h y)):ℂ)=1-a y*a y := by
    change _=1-(A (poleHeightMap h y) 2:ℂ)*(A (poleHeightMap h y) 2:ℂ)
    exact_mod_cast (show horizontalLengthSq (A (poleHeightMap h y))=1-A (poleHeightMap h y) 2*A (poleHeightMap h y) 2 by nlinarith only [sy])
  rw [←den];exact pole_signed_dyad_identity A h y

/-- At a physical mark a lower bound on horizontal length converts the full
angle gradient, the signed axial tilt, and Cartesian director derivatives
into a pointwise estimate of the true divergence remainder times radius. -/
theorem pole_divergence_at_mark {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (h : ℝ) (j : Fin 3) (p : P) :
    let f:=g.frame ![p 0,p 1,h]
    let A:=poleDirector f j
    let x:=f.chart.base.coords
    let r:=Real.exp (p 0)
    let J:=fderiv ℝ A x
    3/4≤horizontalLengthSq (A x) →
    r*|vectorDiv A x-dot (tubeRadialUnit (p 1)) (A x)/r| ≤
      2*‖fderiv ℝ (poleFixedAngle g h j) p‖+2*|A x 2| *(r*(|J (basisVector 0) 2|+|J (basisVector 1) 2|))+r*|J (basisVector 2) 2| := by
  intro f A x r J floor
  let Z:=poleSignedReading A h
  let a (y : P) : ℂ:=A (poleHeightMap h y) 2
  have mk : x=poleHeightMap h p := (g.mark _).trans (pole_height_position h p).symm
  have d : DifferentiableAt ℝ A (poleHeightMap h p) := mk ▸ pole_director_differentiable pos inj f j
  have pull:=d.comp p ((pole_height_smooth h).differentiable (by simp) p)
  have dz : DifferentiableAt ℝ Z p:=((pole_log_factor_smooth 0 (-1)).differentiable (by simp) p).mul
    (poleHorizontalCLM.differentiableAt.comp p pull)
  have da : DifferentiableAt ℝ a p:=Complex.ofRealCLM.differentiableAt.comp p (((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).differentiableAt).comp p pull)
  obtain ⟨reg,unit,_⟩:=pole_fixed_angle_jet g pos inj j h p (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) floor)
  have na : ‖a p‖=|A x 2| := by simp [a,mk]
  have unitA : horizontalLengthSq (A x)+(A x 2)^2=1 := (pole_director_split_germ pos inj f j).self_of_nhds
  have den : 1-a p*a p=(horizontalLengthSq (A x):ℂ) := by
    change 1-(A (poleHeightMap h p) 2:ℂ)*(A (poleHeightMap h p) 2:ℂ)=_
    rw [←mk];exact_mod_cast (by nlinarith only [unitA] : 1-A x 2*A x 2=horizontalLengthSq (A x))
  have length : ‖1-a p*a p‖≤1 := by
    rw [den,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤horizontalLengthSq (A x))];nlinarith [sq_nonneg (A x 2)]
  have sq : ‖Z p‖^2=horizontalLengthSq (A x) := by
    simp only [Z,poleSignedReading,pole_single_spin,norm_mul,pole_undo_spin_norm,one_mul,pole_horizontal_clm_apply,←norm_pow,←mk]
    exact pole_horizontal_square_norm _
  have lower : 1≤2*‖Z p‖ := by
    by_contra! small
    nlinarith [norm_nonneg (Z p),mul_pos (sub_pos.mpr small) (show 0<1+2*‖Z p‖ by positivity)]
  have signed:=pole_signed_angle_derivative_bound dz da (reg.differentiableAt (by decide))
    (pole_signed_dyad_germ g pos inj h j p) lower length unit
  have along:=pole_axial_log_derivative h p d
  change ‖poleLogD a p‖≤_ at along
  rw [←mk] at along
  rw [na] at signed
  have trace:=pole_signed_log_trace h p d
  rw [←mk] at trace
  change (poleLogD Z p).re=r*(vectorDiv A x-J (basisVector 2) 2)-dot (tubeRadialUnit (p 1)) (A x) at trace
  have pr : 0<r:=Real.exp_pos _
  have id : r*(vectorDiv A x-dot (tubeRadialUnit (p 1)) (A x)/r)=(poleLogD Z p).re+r*J (basisVector 2) 2 := by
    rw [trace];field_simp;ring
  conv_lhs => lhs; rw [←abs_of_pos pr]
  rw [←abs_mul,id]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos pr]
  exact add_le_add_right ((Complex.abs_re_le_norm _).trans (signed.trans (add_le_add (pole_logD_opnorm ..)
    (mul_le_mul_of_nonneg_left along (by positivity))))) _
end
end Ericksen.Plane.Dilation
