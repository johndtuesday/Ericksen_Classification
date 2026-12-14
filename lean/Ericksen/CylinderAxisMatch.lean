import Ericksen.CylinderMotionReadings
import Ericksen.CylinderRadialRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- Horizontal spin and translation vanish in the specified cylinder pose. -/
def cylinderCentered (w v : V) := w 0=0 ∧ w 1=0 ∧ v 0=0 ∧ v 1=0

/-- Only tilt and transverse translation contribute to the radial reading. -/
theorem cylinder_reading_radial (w v : V) (r θ z : ℝ) :
    cylinderFieldReading w v r θ z 0=radialVelocity w v θ z := by
  simp [cylinderFieldReading,radialVelocity,radialWave,crossProduct,cyl,F3.rotation,mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- An axis-centered field has tangential reading ωr and constant axial drift. -/
theorem cylinder_reading_centered (w v : V) (h : cylinderCentered w v) (r θ z : ℝ) :
    cylinderFieldReading w v r θ z=![0,w 2*r,v 2] := by
  obtain ⟨hx,hy,ha,hb⟩ := h
  funext i; fin_cases i <;>
    simp [cylinderFieldReading,crossProduct,cyl,F3.rotation,mulVec,dotProduct,Fin.sum_univ_three,hx,hy,ha,hb] <;>
    first | (solve | ring) | linear_combination (w 2*r)*Real.sin_sq_add_cos_sq θ

/-- An unsheared cylinder of unit absolute winding has a repeated
transverse squared stretch, so cannot present a simple principal spectrum. -/
theorem simple_cylinder_nonaffine_parameters {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (inj : Function.Injective d) : m.K≠0 ∨ m.M^2≠1 := by
  by_contra! h
  obtain ⟨hk,hm⟩ := h
  have roots (i : Fin 3) : d i=m.E^2 ∨ d i=m.A^2 := by
    have p := marked_cylinder_characteristic d f m (d i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (d i)),hk,hm] at p
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,mul_one,mul_zero,sub_zero] at p
    rcases mul_eq_zero.mp p.symm with e|e
    · exact Or.inl (sub_eq_zero.mp e).symm
    · rcases mul_eq_zero.mp e with e|e <;> exact Or.inr (sub_eq_zero.mp e).symm
  have h01 : d 0 ≠ d 1 := fun h => (by decide : (0:Fin 3)≠1) (inj h)
  have h02 : d 0 ≠ d 2 := fun h => (by decide : (0:Fin 3)≠2) (inj h)
  have h12 : d 1 ≠ d 2 := fun h => (by decide : (1:Fin 3)≠2) (inj h)
  rcases roots 0 with h|h <;> rcases roots 1 with h'|h' <;> rcases roots 2 with h''|h'' <;> first | exact h01 (h.trans h'.symm) | exact h02 (h.trans h''.symm) | exact h12 (h'.trans h''.symm)

/-- The radial equation of the matched Cartesian fields in log-radius
parameters. It retains the original six affine coefficients on either side. -/
theorem marked_cylinder_radial_match {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    ∀ᶠ q : V in 𝓝 (![Real.log (m.o 0),m.o 1,m.o 2] : V),
      m.A*radialVelocity (cylinderPoseSpin m.g s) (cylinderPoseShift m.g s) (q 1) (q 2)=
      radialVelocity (cylinderPoseSpin m.h t) (cylinderPoseShift m.h t)
        (m.M*q 1+m.K*q 0+ -(m.K*Real.log m.R)) (m.E*q 2) := by
  let o : V := ![Real.log (m.o 0),m.o 1,m.o 2]
  let path := fun q : V => (![Real.exp (q 0),q 1,q 2] : V)
  have ct : Continuous path := by apply continuous_pi; intro i; fin_cases i <;> dsimp [path] <;> fun_prop
  have mark : path o=m.o := by ext i; fin_cases i <;> simp [path,o,Real.exp_log m.regular]
  have near := ct.continuousAt.tendsto.eventually (mark.symm ▸ marked_cylinder_velocity_readings m s t push)
  filter_upwards [near] with q eq
  have first := congrFun eq 0
  have first_row (u : V) : (logShearBlock m.A m.M m.K m.E).mulVec u 0=m.A*u 0 := by
    simp [logShearBlock,mulVec,dotProduct,Fin.sum_univ_three]
  rw [first_row] at first
  simpa only [path,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,zero_mul,add_zero,
    cylinder_reading_radial,Real.log_exp,sub_eq_add_neg] using first

/-- In a regular nonaffine marked cylinder the two specified matched
Killing fields are centered on the axes of its own independent poses. -/
theorem marked_cylinder_centers_fields {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (nonaff : m.K≠0 ∨ m.M^2≠1)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    cylinderCentered (cylinderPoseSpin m.g s) (cylinderPoseShift m.g s) ∧
    cylinderCentered (cylinderPoseSpin m.h t) (cylinderPoseShift m.h t) := by
  have zero := matched_radial_velocity_zero _ _ _ _ _ _ _ _ _ _ m.positive nonaff (marked_cylinder_radial_match m s t push)
  have hm : m.M ≠ 0 := by intro h; simpa [h] using m.volume
  have he : m.E ≠ 0 := by intro h; simpa [h] using m.volume
  constructor
  · apply radial_velocity_centers_axis _ _ _ 1 0 1 0 one_ne_zero one_ne_zero
    simpa using (zero.mono fun _ h => h.1)
  · exact radial_velocity_centers_axis _ _ _ _ _ _ _ hm he (zero.mono fun _ h => h.2)

/-- The signed angular speeds in the two cylinder poses are related by
the actual angular winding, including a simultaneous orientation reversal. -/
theorem marked_cylinder_angular_speeds {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (nonaff : m.K≠0 ∨ m.M^2≠1)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    (cylinderPoseSpin m.h t) 2 = m.M*(cylinderPoseSpin m.g s) 2 := by
  obtain ⟨a,b⟩ := marked_cylinder_centers_fields m s t nonaff push
  have v := (marked_cylinder_velocity_readings m s t push).self_of_nhds
  simp only [cylinder_reading_centered _ _ a,cylinder_reading_centered _ _ b] at v
  have row := congrFun v 1
  simp [logShearBlock,mulVec,dotProduct,Fin.sum_univ_three] at row
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (m.A*m.o 0)*((cylinderPoseSpin m.h t) 2-m.M*(cylinderPoseSpin m.g s) 2)=0 from by linear_combination -row)).resolve_left (mul_ne_zero m.positive.ne' m.regular.ne')

end
end Ericksen.Plane
