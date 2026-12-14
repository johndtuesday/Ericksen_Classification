import Ericksen.UniformMarkedCircleCap

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- The physical closed-circle estimate bounds the source-radius times the
nine-bracket norm across arbitrary charts with the two prescribed slopes.
No common source or target sheet is required. -/
theorem source_mark_bracket_cap {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) (k l : ℝ) :
    ∃ K M : ℝ,0≤M ∧ ∀ (f : BasedFrame d) (r : ℝ),K<r → forwardMatch f s t →
      forceSlope (placed f.chart) s f.chart.base.coords=k → forceSlope (inverseCoord f.chart) t f.point=l →
      speedSq s f.chart.base.coords=pitchSquare s+dot s.spin s.spin*r^2 → r*‖brackets f.state‖≤M := by
  obtain ⟨q,axis,_,_⟩ := angular_speed_profile t ts
  obtain ⟨L,pl,bound⟩ := uniform_marked_circle_cap iso pos inj s t ss ts axis k l
  obtain ⟨C,pc,compare⟩ := uniform_matched_radius_comparison pos s t ss ts
  refine ⟨C*(1+max 1 L),2*C*L,by positivity,?_⟩
  intro f r far push fs bs speed
  let a := Real.sqrt (orbitRadiusSq t q f.point)
  have sq : a^2=orbitRadiusSq t q f.point := Real.sq_sqrt (by unfold orbitRadiusSq dot; exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
  have cmp := compare f r a (Real.sqrt_nonneg _) push speed (sq ▸ axis_speed_profile t ts axis f.point)
  have high : max 1 L<a := by
    by_contra! h
    exact (not_le_of_gt far) (cmp.trans (mul_le_mul_of_nonneg_left (by linarith) pc.le))
  have pa := (le_max_left 1 L).trans_lt high
  have off : foot t.spin (f.point-q)≠0 := by
    intro he
    change a^2=dot (foot t.spin (f.point-q)) (foot t.spin (f.point-q)) at sq
    rw [he] at sq; simp [dot] at sq; linarith
  obtain ⟨m⟩ := physical_meridian_exists t q f.point ts off
  have point := meridianMark_base m m.positive
  have ms := (m.coordinate_readings m.positive 0).2
  change orbitRadiusSq t q (meridianMark m (meridianBase m m.positive))=_ at ms
  rw [point,←sq] at ms
  have am : a=m.radius := (sq_eq_sq₀ (Real.sqrt_nonneg _) m.positive.le).mp ms
  have cap := bound f m push fs bs (am ▸ (le_max_right 1 L).trans_lt high)
  rw [←am] at cap
  calc
    r*‖brackets f.state‖ ≤ (2*C*a)*‖brackets f.state‖ :=
      mul_le_mul_of_nonneg_right (cmp.trans (by nlinarith only [mul_nonneg pc.le (sub_nonneg.mpr pa.le)])) (norm_nonneg _)
    _ = (2*C)*(a*‖brackets f.state‖) := by ring
    _ ≤ 2*C*L := mul_le_mul_of_nonneg_left cap.le (by positivity)

end
end Ericksen.Plane.ScrewExterior
