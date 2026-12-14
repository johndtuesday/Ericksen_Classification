import Ericksen.PolarPressureLaplacianBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Squared length of the orthogonal projection to the fixed Cartesian xy-plane. -/
def horizontalLengthSq (v : V) : ℝ := (v 0)^2 + (v 1)^2

/-- Cartesian doubled angle of an unoriented physical line with nonzero
horizontal projection. Changing the sign of the director preserves the reading. -/
def horizontalLineAngle (a : V → V) (x : V) : ℂ :=
  ((a x 0 : ℂ) + Complex.I * (a x 1 : ℂ))^2 / (horizontalLengthSq (a x) : ℂ)

/-- The modulus of the normalized square is exactly one wherever the
projection is nonzero, independently of the length of the original vector. -/
theorem horizontal_line_angle_norm (a : V → V) (x : V) (nz : 0 < horizontalLengthSq (a x)) :
    ‖horizontalLineAngle a x‖ = 1 := by
  let w : ℂ := (a x 0 : ℂ) + Complex.I * (a x 1 : ℂ)
  have eq : Complex.normSq w = horizontalLengthSq (a x) := by
    simp [w, Complex.normSq_apply, horizontalLengthSq, pow_two]
  change ‖w^2 / (horizontalLengthSq (a x) : ℂ)‖ = 1
  rw [norm_div, norm_pow, Complex.sq_norm, eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos nz, div_self nz.ne']

/-- Negating a signed director does not change its unoriented angle. -/
theorem horizontal_line_angle_neg (a : V → V) : horizontalLineAngle (-a) = horizontalLineAngle a := by
  funext x
  simp only [horizontalLineAngle, Pi.neg_apply, horizontalLengthSq, neg_sq, Complex.ofReal_neg, mul_neg,
    ←neg_add, neg_sq]

/-- The doubled angle has a nonsingular denominator on one positive subcap
for both transverse labels and every lifted longitude. The squared
horizontal length there is at least three quarters. -/
theorem pole_horizontal_length_floor {d c q U spinRate S e s δ B i} (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ∀ z : poleSide e, poleSideRadius z ≤ t →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j, j ≠ i → 3/4 ≤ horizontalLengthSq (poleDirector f j f.chart.base.coords) := by
  obtain ⟨A,pA,small⟩ := pole_other_director_axial pos inj g H L
  let t := min s (1 / (2 * (A + 1)))
  have den : 0 < 2 * (A + 1) := by linarith
  refine ⟨t,lt_min L.width (one_div_pos.mpr den),min_le_left ..,?_⟩
  intro z h f j other
  let v := poleDirector f j f.chart.base.coords
  have h₁ : |v 2| ≤ A * poleSideRadius z := small z (h.trans (min_le_left ..)) j other
  have h₂ := (le_div_iff₀ den).mp (h.trans (min_le_right ..))
  have pr : 0 ≤ poleSideRadius z := (Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  have smallz : |v 2| ≤ 1/2 := by nlinarith
  have hv := (pole_director_germ pos inj f).self_of_nhds.1 j j
  change (∑ a, v a * v a) = _ at hv
  simp only [Fin.sum_univ_three, if_true, if_pos rfl] at hv
  have v2 := (sq_le_sq₀ (abs_nonneg (v 2)) (by norm_num : (0:ℝ) ≤ 1/2)).mpr smallz
  change 3/4 ≤ (v 0)^2 + (v 1)^2
  rw [sq_abs] at v2
  nlinarith only [hv,v2]

end
end Ericksen.Plane.Dilation
