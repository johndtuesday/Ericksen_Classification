import Ericksen.AngularCurrentSquare

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- A positive squared target radius and a nonnegative current square
realize the trace and volume at one label by an explicit Cartesian
position and velocity. Their directions require no integrated phase. -/
theorem cylindrical_jet_bounds {H Z : ℝ → ℝ} {t T k η : ℝ} (ht : t∈Ioo (-1:ℝ) 1) (rad : 0<H t)
    (current : 0≤arcCurrentSquare T k η H Z t) (volume : k*(H t*deriv Z t-Z t*deriv H t/2)=1) :
    let N := H t+(Z t)^2
    0<N ∧ 1≤T^2*N ∧ N≤T ∧ k^2*H t≤T*(1-t^2) := by
  let w := 1-t^2
  let R := Real.sqrt (H t)
  let j := Real.sqrt (arcCurrentSquare T k η H Z t)
  let U : V := ![R,0,Z t]
  let D : V := ![deriv H t/(2*R),j/(w*R),deriv Z t]
  have pw : 0<w := by dsimp [w]; nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  have pr : 0<R := Real.sqrt_pos.mpr rad
  have r2 : R^2=H t := Real.sq_sqrt rad.le
  have j2 : j^2=arcCurrentSquare T k η H Z t := Real.sq_sqrt current
  change j^2=H t*(w*T-w*(H t+(Z t)^2+η^2*k^2*H t)-k^2*H t)-w^2*((deriv H t)^2/4+H t*(deriv Z t)^2) at j2
  rw [←r2] at j2 volume
  have vol : dot U (crossProduct ((axisRotation k).field U) D)=1 := by
    simp [U,D,axis_rotation_field,dot,cross_apply,Fin.sum_univ_three]; field_simp [pr.ne',pw.ne'] at volume ⊢
    linear_combination R*volume
  have tr : w*dot (U+η • (axisRotation k).field U) (U+η • (axisRotation k).field U)+
      dot ((axisRotation k).field U) ((axisRotation k).field U)+w^2*dot D D=w*T := by
    simp [U,D,axis_rotation_field,dot,Fin.sum_univ_three]
    field_simp [pr.ne',pw.ne']
    linear_combination (norm := ring_nf) 4*w^2*R^2*j2
  have geom := meridian_jet_distortion U D (η:=η) ht tr vol
  have norm : dot U U=H t+(Z t)^2 := by simp [U,dot,Fin.sum_univ_three,←r2]; ring
  simpa only [norm,U,cons_val_zero,cons_val_one,zero_pow (by decide : 2≠0),add_zero,r2] using geom

/-- On a connected open interval, analytic radius squared and signed
height from one physical germ inherit the distortion bounds if the
derivative of its weighted angular current has an analytic extension.
In particular the squared radius stays strictly positive throughout. -/
theorem analytic_cylindrical_arc_bounds {d : V} {G : P → P} {k u : ℝ} {U : Set ℝ}
    (op : IsOpen U) (conn : IsPreconnected U) (inside : U ⊆ Ioo (-1:ℝ) 1) (hu : u∈U)
    (m : RealizedMeridianMark d G k (unitMeridian u)) {H Z F : ℝ → ℝ}
    (hr : H =ᶠ[𝓝 u] arcRadiusSq (placed m.frame.chart ∘ cartesianMeridian))
    (hz : Z =ᶠ[𝓝 u] fun t => placed m.frame.chart (cartesianMeridian t) 2)
    (aH : AnalyticOnNhd ℝ H U) (aZ : AnalyticOnNhd ℝ Z U) (aF : AnalyticOnNhd ℝ F U)
    (current : ∀ᶠ t in 𝓝 u,HasDerivAt (arcCurrent (placed m.frame.chart ∘ cartesianMeridian)) (F t) t) :
    ∀ t ∈ U,let N := H t+(Z t)^2
            let T := (diagonal d).trace
            0<H t ∧ 1≤T^2*N ∧ N≤T ∧ k^2*H t≤T*(1-t^2) := by
  let T := (diagonal d).trace
  let S := arcCurrentSquare T k m.drift H Z
  have aS : AnalyticOnNhd ℝ S U := by
    intro t ht
    change AnalyticAt ℝ (fun x => arcCurrentSquare T k m.drift H Z x) t
    unfold arcCurrentSquare
    simp only [div_eq_mul_inv]
    repeat' first | exact analyticAt_const | exact analyticAt_id | exact aH t ht | exact aZ t ht
                  | exact (aH t ht).deriv | exact (aZ t ht).deriv
                  | apply AnalyticAt.sub | apply AnalyticAt.add | apply AnalyticAt.mul
  have g := physical_arc_current_square (inside hu) m hr hz
  have nonneg := continued_current_square_nonnegative op conn hu aS aF (g.mono fun _ h => h.1) current
  have aV : AnalyticOnNhd ℝ (fun t => k*(H t*deriv Z t-Z t*deriv H t/2)) U := fun t ht =>
    analyticAt_const.mul (((aH t ht).mul (aZ t ht).deriv).sub (((aZ t ht).mul (aH t ht).deriv).div analyticAt_const (by norm_num : (2:ℝ)≠0)))
  have vol := aV.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (1:ℝ)) (fun _ _ => analyticAt_const) conn hu (g.mono fun _ h => h.2)
  have start : 0<H u := hr.self_of_nhds ▸ m.offAxis
  have pos (t : ℝ) (ht : t∈U) : 0<H t := by
    apply lt_of_not_ge
    intro neg
    obtain ⟨z,hzU,zero⟩ := conn.intermediate_value ht hu aH.continuousOn (show (0:ℝ)∈Icc (H t) (H u) from ⟨neg,start.le⟩)
    have ns := nonneg z hzU
    have v := vol hzU
    have bound := inside hzU
    have w : 0<1-z^2 := by nlinarith only [mul_pos (sub_pos.mpr bound.2) (show 0<1+z by linarith only [bound.1])]
    change 0≤arcCurrentSquare T k m.drift H Z z at ns
    simp only [arcCurrentSquare,zero,zero_mul,mul_zero,zero_sub,add_zero] at ns
    have dd : deriv H z=0 := by
      by_contra ne
      have pp := mul_pos (sq_pos_of_pos w) (div_pos (sq_pos_of_ne_zero ne) (by norm_num : (0:ℝ)<4))
      linarith only [ns,pp]
    change k*(H z*deriv Z z-Z z*deriv H z/2)=1 at v
    simp [zero,dd] at v
  intro t ht
  exact ⟨pos t ht,(cylindrical_jet_bounds (inside ht) (pos t ht) (nonneg t ht) (vol ht)).2⟩

end
end Ericksen.Plane
