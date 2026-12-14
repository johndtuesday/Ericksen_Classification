import Ericksen.CircleIndexHomotopy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

/-- In a closed unit disk with at most one possible zero p, a positive
circle about p carries the same winding as the outer boundary whenever
the small closed disk is contained in the unit disk. Internal tangency of
the two disks is allowed. -/
theorem disk_single_zero_excision (F : ℂ → ℂ) (p : ℂ) (r : ℝ) (k : ℤ)
    (reg : ContinuousOn F (Metric.closedBall 0 1))
    (off : ∀ z,‖z‖≤1 → z≠p → F z≠0) (inside : ‖p‖<1) (pos : 0<r)
    (fits : ‖p‖+r≤1) (inner : hasCircleIndex (fun t=>F (circleMap p r t)) k) :
    hasCircleIndex (fun t=>F (circleMap 0 1 t)) k := by
  let radius (s : ℝ):=(1-s)+s*r
  let path (q : unitInterval × Metric.sphere (0:ℂ) 1) : ℂ :=
    (q.1.val:ℂ)*p + (radius q.1.val:ℂ)*q.2
  have cr : Continuous radius:= (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
  have scont : Continuous (fun q : unitInterval × Metric.sphere (0:ℂ) 1=>q.1.val):=
    continuous_subtype_val.comp continuous_fst
  have cpath : Continuous path:=((Complex.continuous_ofReal.comp scont).mul continuous_const).add
    ((Complex.continuous_ofReal.comp (cr.comp scont)).mul (continuous_subtype_val.comp continuous_snd))
  have pr (s : unitInterval) : 0<radius s.val:=by
    dsimp [radius]
    rcases eq_or_lt_of_le s.property.1 with e | e
    · rw [←e];norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos e pos)
  have mag (q : unitInterval × Metric.sphere (0:ℂ) 1) :
      ‖(radius q.1.val:ℂ)*(q.2:ℂ)‖=radius q.1.val := by
    have n : ‖(q.2:ℂ)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using q.2.property
    simp [norm_mul,n,abs_of_pos (pr _)]
  have bound (q) : ‖path q‖≤1 := by
    apply (norm_add_le _ _).trans
    rw [mag,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q.1.property.1]
    dsimp [radius];nlinarith only [mul_nonneg q.1.property.1 (sub_nonneg.mpr fits)]
  have avoids (q) : path q≠p := by
    intro eq
    have step : (radius q.1.val:ℂ)*(q.2:ℂ) = ((1-q.1.val:ℝ):ℂ)*p := by
      push_cast;dsimp [path] at eq;linear_combination eq
    have lengths := congrArg norm step
    rw [mag,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.1.property.2)] at lengths
    have lt : (1-q.1.val)*‖p‖ < radius q.1.val := by
      by_cases one : q.1.val=1
      · simp [one,radius,pos]
      · dsimp [radius]
        nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne q.1.property.2 one)) (sub_pos.mpr inside),
          mul_nonneg q.1.property.1 pos.le]
    exact lt.ne lengths.symm
  have cF:=reg.comp_continuous cpath (fun q=>by simpa [Metric.mem_closedBall] using bound q)
  have h:=circle_index_family (fun q=>F (path q)) cF (fun q=>off _ (bound q) (avoids q)) 1 0 k
    (by simpa [path,radius,windingMark,circleMap,circleMap_zero] using inner)
  simpa [path,radius,windingMark,circleMap_zero] using h

end
end Ericksen.Plane.Dilation
