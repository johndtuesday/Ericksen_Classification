import Ericksen.PolarUnitAmplitude

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- All lifted shell labels on the same open hemisphere as the selected pole. -/
def poleSide (e : ℝ) := {z : shellStrip // 0<Real.cos e*Real.cos z.val.1}

/-- Radius on the physical unit section, increasing from zero at the selected pole. -/
def poleSideRadius {e : ℝ} (z : poleSide e) : ℝ := Real.sin z.val.val.1

/-- The unwrapped hemisphere labels carry their actual measured amplitude. -/
def poleSideReading {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) {e : ℝ}
    (z : poleSide e) : ℝ := poleShellReading g z.val

/-- The chord bound controls colatitude by cylindrical radius on both open
hemispheres, independently of the longitude. -/
theorem pole_side_angle_bound {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : poleSide e) :
    |z.val.val.1-e|≤(Real.pi/2)*poleSideRadius z := by
  let a:=z.val.val.1
  have ap : 0<a:=z.val.property.1.1
  have aπ : a<Real.pi:=z.val.property.1.2
  have cap (v : ℝ) (vp : 0≤v) (hi : v≤Real.pi) (cv : 0<Real.cos v) : v≤Real.pi/2*Real.sin v:=by
    have vh : v<Real.pi/2:=by rw [←Real.arccos_cos vp hi];exact Real.arccos_lt_pi_div_two.mpr cv
    have h:=Real.mul_le_sin vp vh.le
    have hh:=mul_le_mul_of_nonneg_left h Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at hh
    linarith
  have side : 0<Real.cos e*Real.cos a:=z.property
  rcases pole with rfl|rfl
  · simpa [a,abs_of_pos ap,poleSideRadius] using cap a ap.le aπ.le (by simpa using side)
  · have h:=cap (Real.pi-a) (by linarith) (by linarith) (by simpa [Real.cos_pi_sub] using side)
    rw [Real.sin_pi_sub] at h
    change |a-Real.pi|≤Real.pi/2*Real.sin a
    rwa [abs_of_neg (sub_neg.mpr aπ),neg_sub]

/-- Convergence of physical radii to zero on a fixed hemisphere forces the
actual colatitudes to approach its pole. Integer windings are unrestricted. -/
theorem pole_side_toward {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : ℕ→poleSide e)
    (small : Tendsto (fun n=>poleSideRadius (z n)) atTop (𝓝 0)) :
    Tendsto (fun n=>(z n).val.val.1) atTop (𝓝 e) := by
  apply (tendsto_iff_dist_tendsto_zero).mpr
  apply squeeze_zero (fun _=>dist_nonneg) (fun n=>show dist (z n).val.val.1 e≤Real.pi/2*poleSideRadius (z n) by simpa only [Real.dist_eq] using pole_side_angle_bound pole (z n))
  simpa using small.const_mul (Real.pi/2)

/-- Two points on the same side as a selected pole have axial heights of
the same sign. Conversely a disk point on the same side as a marked point
belongs to that same polar hemisphere. -/
theorem pole_side_of_same_height {e : ℝ} {u v : shellStrip}
    (side : 0<Real.cos e*Real.cos u.val.1) (same : 0<Real.cos u.val.1*Real.cos v.val.1) :
    0<Real.cos e*Real.cos v.val.1 := by
  rcases mul_pos_iff.mp side with h|h <;> rcases mul_pos_iff.mp same with k|k
  · exact mul_pos h.1 k.2
  · linarith [h.2,k.1]
  · linarith [h.2,k.1]
  · exact mul_pos_of_neg_of_neg h.1 k.2

end
end Ericksen.Plane.Dilation
