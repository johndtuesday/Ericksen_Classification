import Ericksen.PolarComplementaryAngles
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The real part of the de-rotated horizontal number is the radial component
of the actual director in the cylindrical orthonormal frame. -/
theorem pole_horizontal_real_radial (θ : ℝ) (v : V) :
    (poleUndoSpin θ*poleHorizontalNumber v).re=dot (tubeRadialUnit θ) v := by
  have eq : poleUndoSpin θ=(Real.cos θ:ℂ)-Complex.I*(Real.sin θ:ℂ) := by
    rw [poleUndoSpin,show -Complex.I*(θ:ℂ)=(-θ:ℂ)*Complex.I by ring,Complex.exp_mul_I];simp;ring
  rw [eq];simp only [poleHorizontalNumber,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];simp [dot,tubeRadialUnit,cyl,Fin.sum_univ_three]

/-- At any lifted mark the real doubled angle gives the squared radial
component after multiplication by the physical squared horizontal length. -/
theorem pole_angle_radial_square {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (h : ℝ) (j : Fin 3) (p : P) :
    let f:=g.frame ![p 0,p 1,h]
    let v:=poleDirector f j f.chart.base.coords
    2*(dot (tubeRadialUnit (p 1)) v)^2=horizontalLengthSq v*(1+(poleFixedAngle g h j p).re) := by
  intro f v
  let z:=poleUndoSpin (p 1)*poleHorizontalNumber v
  let H:=horizontalLengthSq v
  have normz : ‖z^2‖=H := by simp [z,mul_pow,norm_mul,norm_pow,pole_undo_spin_norm,←pole_horizontal_square_norm,H]
  have normSq : z.re^2+z.im^2=H := by rw [norm_pow,Complex.sq_norm,Complex.normSq_apply] at normz;simpa only [pow_two] using normz
  have angle : poleFixedAngle g h j p=z^2/(H:ℂ) := by
    rw [pole_fixed_is_lifted,poleLiftedAngle]
    have moment : poleLiftedMoment g j ![p 0,p 1,h]=z^2 := by dsimp only [poleLiftedMoment,z,v,f];rw [g.mark];rfl
    rw [moment,normz]
  have prod : (H:ℂ)*poleFixedAngle g h j p=z^2 := by
    rw [angle]
    by_cases hz : H=0
    · rw [norm_eq_zero.mp (normz.trans hz)];simp
    · field_simp [Complex.ofReal_ne_zero.mpr hz]
  have re:=congrArg Complex.re prod
  simp [Complex.mul_re,pow_two] at re
  change 2*(dot (tubeRadialUnit (p 1)) v)^2=H*(1+(poleFixedAngle g h j p).re)
  rw [←pole_horizontal_real_radial];change 2*z.re^2=_
  nlinarith only [re,normSq]

/-- The unnormalized line moment preserves the physical squared horizontal
length along a similarity orbit. The director sign can change between charts. -/
theorem pole_horizontal_length_orbit {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (j : Fin 3) (x : V) (t : ℝ) :
    let f:=g.frame x
    let y:=poleLiftOrbit w x t
    let a:=g.frame y
    horizontalLengthSq (poleDirector a j a.chart.base.coords)=horizontalLengthSq (poleDirector f j f.chart.base.coords) := by
  have num (x : V) : ‖poleLiftedMoment g j x‖=horizontalLengthSq (poleDirector (g.frame x) j (g.frame x).chart.base.coords) := by
    rw [g.mark,poleLiftedMoment,mul_pow,norm_mul,norm_pow,pole_undo_spin_norm,one_pow,one_mul,pole_horizontal_square_norm]
  have d:=pole_lifted_moment_deriv g pos inj H j x
  have eq:=is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [pole_lift_orbit_zero] at eq
  exact (num _).symm.trans ((congrArg norm eq).trans (num x))

/-- On a common cap in relative radius the two transverse horizontal
projections have squared length at least three quarters on every signed plane. -/
theorem pole_relative_length_floor {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (iso : PoleIsolatedLabel g e i s δ B) :
    ∃ a : ℝ,0<a ∧ ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,Real.exp (p 0)/|h|≤a → ∀ j,j≠i →
      let f:=g.frame ![p 0,p 1,h]
      3/4≤horizontalLengthSq (poleDirector f j f.chart.base.coords) := by
  obtain ⟨a,pa,_,floor⟩:=pole_horizontal_length_floor pos inj g H iso
  refine ⟨a,pa,?_⟩;intro h side p small j hj
  have nh : 0 < |h| := abs_pos.mpr (right_ne_zero_of_mul side.ne')
  obtain ⟨t,z,mk,rad,bd⟩:=pole_log_shell_representative w e h |h| side nh le_rfl p
  have orbit : poleLiftOrbit w ![p 0,p 1,h] t=poleUnitLabel z.val := by
    convert mk using 1
  have same:=pole_horizontal_length_orbit g pos inj H j ![p 0,p 1,h] t
  dsimp only at same ⊢
  rw [orbit] at same
  exact (floor z (rad.le.trans (bd.trans small)) j hj).trans same.le
end
end Ericksen.Plane.Dilation
