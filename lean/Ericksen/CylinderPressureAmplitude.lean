import Ericksen.CylinderAmplitudeCurrent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- A centered pose reads the magnitude of the original Cartesian spin,
including improper coordinate poses and either angular orientation. -/
theorem cylinder_centered_speed (g : Motion) (s : Generator 0)
    (center : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) :
    Real.sqrt (dot s.spin s.spin)=|(cylinderPoseSpin g s) 2| := by
  rw [←cylinder_pose_spin_norm g s]
  simp [dot,Fin.sum_univ_three,center.1,center.2.1,←pow_two,Real.sqrt_sq_eq_abs]

/-- The angular diagonal of the cylinder Gram is measured by the actual
angular-speed ratio divided by the absolute axial scale. -/
theorem marked_cylinder_measured_diagonal {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (nonaff : m.K≠0 ∨ m.M^2≠1) (ns : s.spin≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    (Real.sqrt (dot t.spin t.spin)/Real.sqrt (dot s.spin s.spin))/|m.E|=m.A^2*m.M^2 := by
  obtain ⟨cs,ct⟩ := marked_cylinder_centers_fields m s t nonaff push
  have ss := cylinder_centered_speed _ _ cs
  have hp : 0 < dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have hn : |(cylinderPoseSpin m.g s) 2| ≠ 0 := ss ▸ (Real.sqrt_pos.mpr hp).ne'
  rw [ss,cylinder_centered_speed _ _ ct,marked_cylinder_angular_speeds m s t nonaff push,abs_mul,
    mul_div_cancel_right₀ _ hn,marked_cylinder_angular_scale m]

/-- Full pressure amplitude in terms of the specified angular speeds.
The complementary stretches can be ordered with the measured diagonal
strictly between them whenever either longitudinal slope is nonzero. -/
theorem realized_cylinder_pressure_amplitude {d : V} {s t : Generator 0} {k l : ℝ} {z : Vec 17 × V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) (slope : k≠0 ∨ l≠0)
    (realized : realizedAngularCylinder d s t k l z) :
    let G := dot s.spin s.spin
    let κ := Real.sqrt (dot t.spin t.spin)/Real.sqrt G
    ∃ i j n : Fin 3, i≠j ∧ i≠n ∧ j≠n ∧ k≠0 ∧ -l/k=d i ∧
      let β := κ/Real.sqrt (d i)
      d j<β ∧ β<d n ∧ k^2=4*G*(β-d j)*(d n-β) := by
  intro G κ
  obtain ⟨hk,_,_⟩ := realized_cylinder_signed_spectrum pos inj slope realized
  obtain ⟨f,a,b,_,_,_,ar,br,_,_,_,_,_,push,plus,minus,⟨m⟩⟩ := realized
  have sa : a.spin=s.spin := by simp only [Generator.spin,ar]
  have tb : b.spin=t.spin := by simp only [Generator.spin,br]
  have na : a.spin≠0 := sa ▸ ns
  have aff := simple_cylinder_nonaffine_parameters f m inj
  obtain ⟨i,ax⟩ := marked_cylinder_axial_stretch f m
  have rest : ∃ j n : Fin 3, i≠j ∧ i≠n ∧ j≠n := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨j,n,ij,ih,jh⟩ := rest
  have ratio : -l/k=d i := by
    have v := marked_cylinder_slope_identity m f.inc.1 a b push
    change forceSlope (inverseCoord f.chart) b f.point = -(m.E^2*forceSlope (placed f.chart) a f.chart.base.coords) at v
    rw [plus,minus] at v
    rw [v,neg_neg,mul_div_cancel_right₀ _ hk,ax]
  let β := κ/Real.sqrt (d i)
  have meas : β=m.A^2*m.M^2 := by
    change (Real.sqrt (dot t.spin t.spin)/Real.sqrt (dot s.spin s.spin))/Real.sqrt (d i)=_
    rw [ax,Real.sqrt_sq_eq_abs,←sa,←tb]
    exact marked_cylinder_measured_diagonal m a b aff na push
  have center := (marked_cylinder_centers_fields m a b aff push).1
  have speed := cylinder_centered_speed _ _ center
  have gs : G=((cylinderPoseSpin m.g a) 2)^2 := by
    have sq := congrArg (fun e : ℝ => e^2) speed
    have nn : 0 ≤ dot a.spin a.spin := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    dsimp only at sq
    rw [Real.sq_sqrt nn,sq_abs,sa] at sq
    exact sq
  have val := marked_cylinder_forward_amplitude m a center
  rw [plus] at val
  have hsq := marked_cylinder_shear_square d f m i j n ij ih jh ax
  have amp : k^2=4*G*(β-d j)*(d n-β) := by
    rw [meas,gs,val]
    linear_combination 4*((cylinderPoseSpin m.g a) 2)^2*hsq
  have positive : 0<(β-d j)*(d n-β) := by
    have h : 0<(4*G)*((β-d j)*(d n-β)) := by rw [←mul_assoc,←amp]; exact sq_pos_of_ne_zero hk
    exact pos_of_mul_pos_right h (by rw [gs]; positivity)
  rcases mul_pos_iff.mp positive with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact ⟨i,j,n,ij,ih,jh,hk,ratio,sub_pos.mp lo,sub_pos.mp hi,amp⟩
  · refine ⟨i,n,j,ih,ij,jh.symm,hk,ratio,sub_neg.mp hi,sub_neg.mp lo,?_⟩
    dsimp only
    change k^2=4*G*(β-d n)*(d j-β)
    linarith only [amp]

/-- The calibrated whole-half-plane family realizes the same ordered pressure
amplitude in its physical closure, with the prescribed motion readings. -/
theorem compact_meridian_family_pressure_amplitude (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (bound : DimensionBound d) (iso : IsolatedBrackets d) (circle : CircleGeometry)
    (circles : ∀ y : P, 0 < y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v = ‖brackets (dilation (y 0) (g y).state)‖) :
    ∃ z ∈ closure (rotationReading (fun q => (g q).state) u '' {y | 0 < y 0}),
      realizedAngularCylinder d s t k l z ∧ 
        ∃ i j n : Fin 3, i≠j ∧ i≠n ∧ j≠n ∧ k≠0 ∧ -l/k=d i ∧
          let G := dot s.spin s.spin
          let β := (Real.sqrt (dot t.spin t.spin)/Real.sqrt G)/Real.sqrt (d i)
          d j<β ∧ β<d n ∧ k^2=4*G*(β-d j)*(d n-β) := by
  obtain ⟨z,hz,realized⟩ := cylinder_from_compact_meridian_family d g u s t k l pos inj ns nt ps pt
    slope input agree bound iso circle circles
  exact ⟨z,hz,realized,realized_cylinder_pressure_amplitude pos inj ns slope realized⟩

end
end Ericksen.Plane
