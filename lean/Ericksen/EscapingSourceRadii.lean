import Ericksen.LocalAngularBlowdown

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- Along any sequence of actual matched representatives at escaping
target radii the measured source radii escape as well, uniformly in the
axial labels and signed frames. The square root has its exact physical
square at every index, including initial marks on the source axis. -/
theorem escaping_source_radii {d : V} (pos : ∀ i,0<d i) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin≠0) {q c p : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q p) {r : ℝ} (u : ℕ → Domain r) (h : ℕ → BasedFrame d)
    (points : ∀ n,(h n).point=meridianMark m (u n)) (matched : ∀ n,forwardMatch (h n) s t)
    (far : Tendsto (fun n => (u n).val 0) atTop atTop) :
    let δ := fun n => Real.sqrt (orbitRadiusSq s c (h n).chart.base.coords)
    Tendsto δ atTop atTop ∧ (∀ n,0≤δ n) ∧ (∀ n,δ n^2=orbitRadiusSq s c (h n).chart.base.coords) ∧
      ∀ᶠ n in atTop,0<δ n := by
  intro δ
  let H := Finset.univ.sup' Finset.univ_nonempty d
  have hh : 0<H := (pos 0).trans_le (Finset.le_sup' _ (Finset.mem_univ 0))
  have sp (g : Generator 0) (nonzero : g.spin≠0) : 0<dot g.spin g.spin :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => nonzero (dotProduct_self_eq_zero.mp e.symm))
  let A := dot s.spin s.spin
  let D := dot t.spin t.spin
  have ha : 0<A := sp s ss
  have hd : 0<D := sp t ts
  have sq (n : ℕ) : δ n^2=orbitRadiusSq s c (h n).chart.base.coords := by
    apply Real.sq_sqrt
    unfold orbitRadiusSq dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have escape : Tendsto δ atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    let N := max 0 B
    let M := (H*(pitchSquare s+A*N^2)-pitchSquare t)/D
    filter_upwards [far.eventually (eventually_gt_atTop (Real.sqrt (max 0 M)))] with n high
    let b := (u n).val 0
    have pb : 0<b := (Real.sqrt_nonneg _).trans_lt high
    have large : M<b^2 :=
      (le_max_right 0 M).trans_lt ((Real.sq_sqrt (le_max_left 0 M)) ▸ (sq_lt_sq₀ (Real.sqrt_nonneg _) pb.le).mpr high)
    have lower := (div_lt_iff₀ hd).mp large
    have strict : H*(pitchSquare s+A*N^2)<pitchSquare t+D*b^2 := by linarith only [lower,mul_comm (b^2) D]
    have speed := (matched_square_bounds pos
      (fun i => ⟨(pos i).le,Finset.le_sup' _ (Finset.mem_univ i)⟩) (h n) s t (matched n)).2
    rw [axis_speed_profile s ss ca,axis_speed_profile t ts qa,points n] at speed
    have rt : orbitRadiusSq t q (meridianMark m (u n))=b^2 := (m.coordinate_readings pb ((u n).val 1)).2
    rw [rt] at speed
    have gap : N^2<δ n^2 := by
      rw [sq]
      exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (lt_of_mul_lt_mul_left (strict.trans_le speed) hh.le)) ha.le
    exact (le_max_right 0 B).trans ((sq_lt_sq₀ (le_max_left ..) (Real.sqrt_nonneg _)).mp gap).le
  exact ⟨escape,fun _ => Real.sqrt_nonneg _,sq,escape.eventually (eventually_gt_atTop 0)⟩

end
end Ericksen.Plane.CylinderModes
