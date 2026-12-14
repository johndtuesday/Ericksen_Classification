import Ericksen.ProperPhysicalRow

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

private theorem eval_reading (Y : Generator 1) (s : OrbitSection) (x : P) :
    (properOrbitReading Y s x).velocity x=properSectionVelocity Y (Y.field s.origin) s.scale s.position x:=by
  simp [properOrbitReading,OrbitSection.velocity,Generator.field]

/-- The signed determinant with the true finite proper velocity has the
oriented logarithmic-spiral limit, including the sign of its winding. -/
theorem proper_density_limit {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0)) {x} (hx : x∈c.patch) :
    Tendsto (fun n=>(properOrbitReading Y (s n) x).density x) atTop
      (𝓝 (Real.exp (2*x 0)*M*planeArea w.plane w.velocity)) := by
  have inc:=(properIncrement Y).continuous.continuousAt.tendsto.comp (w.displacement_limit x hx)
  have vel : Tendsto (fun n=>(properOrbitReading Y (s n) x).velocity x) atTop (𝓝 w.velocity):=by
    simp only [eval_reading]
    simpa only [properSectionVelocity,zero_smul,add_zero] using base.add (small.smul inc)
  let f := fun y => w.plane (planar M L y-planar M L c.base)
  let J := fun i => dir (basisVector i) (planar M L) x
  have d := w.plane.hasFDerivAt.comp x ((planar_area M L x).1.hasFDerivAt.sub_const (planar M L c.base))
  have lim (i) : Tendsto (fun n => (s n).tangent i x) atTop (𝓝 (w.plane (J i))) := by
    have df := derivative_limit_of_jets Metric.isOpen_ball w.positions.lower.lower.lower w.displacement_limit hx
    have ev := (ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp df
    change Tendsto _ _ (𝓝 (fderiv ℝ f x (basisVector i))) at ev
    rwa [show fderiv ℝ f x=_ from d.fderiv] at ev
  have cont : Continuous (fun z : V × V × V => dot z.1 (crossProduct z.2.1 z.2.2)) := by
    simp [dot,Fin.sum_univ_three,crossProduct]; fun_prop
  have tot := cont.continuousAt.tendsto.comp (vel.prodMk_nhds ((lim 0).prodMk_nhds (lim 1)))
  change Tendsto (fun n => (properOrbitReading Y (s n) x).density x) atTop (𝓝 (dot w.velocity (crossProduct (w.plane (J 0)) (w.plane (J 1))))) at tot
  rwa [section_area_change,show J 0 0*J 1 1-J 0 1*J 1 0=Real.exp (2*x 0)*M from (planar_area M L x).2] at tot

/-- A common first derivative bound for the signed proper densities comes
directly from the Cartesian position jets, before inverting any metric. -/
theorem proper_density_jets {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0)) :
    UniformJets 1 c.patch (fun n x=>(properOrbitReading Y (s n) x).density x) := by
  have op : IsOpen c.patch:=isOpen_ball
  have vel:=proper_velocity_jets op Y (fun n=>Y.field (s n).origin) (fun n=>(s n).scale)
    (fun n=>(s n).position) 1 w.positions.lower.lower.lower.lower (bounded_sequence base) (bounded_sequence small)
  have T (i) : UniformJets 1 c.patch (fun n => (s n).tangent i) := w.positions.lower.lower.lower.basisPartial i
  have cr : UniformJets 1 c.patch (fun n y => crossProduct ((s n).tangent 0 y) ((s n).tangent 1 y)) := by
    apply UniformJets.pi op; intro i
    have a (k) (j : Fin 3) := (T k).map op (ContinuousLinearMap.proj (R := ℝ) j)
    fin_cases i <;> exact ((a _ _).mul op (a _ _)).sub op ((a _ _).mul op (a _ _))
  exact dot_family op (vel.congrOn op fun n x _=>(eval_reading Y (s n) x).symm) cr


/-- On the entire bounded disk the signed proper section density is bounded
away from zero on one tail. The numerical bound depends on the disk and
limiting velocity, and is independent of the label and the sequence index. -/
theorem proper_density_floor {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0))
    (pv : 0<dot w.velocity w.velocity) (nm : M≠0) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ x∈c.patch,δ≤|(properOrbitReading Y (s n) x).density x| := by
  let A := M*planeArea w.plane w.velocity
  have pa : A≠0 := by
    apply mul_ne_zero nm
    intro zero
    have sq := w.area_sq
    rw [zero,zero_pow (by decide : 2≠0)] at sq
    exact (mul_pos (pow_pos w.positive _) pv).ne' sq.symm
  let d := Real.exp (2*(c.base 0-c.radius))*|A|
  have pd : 0<d := mul_pos (Real.exp_pos _) (abs_pos.mpr pa)
  refine ⟨d/2,half_pos pd,uniform_margin_on_ball (proper_density_jets w Y base small) pd (fun _ hx=>proper_density_limit w Y base small hx) ?_⟩
  intro x hx
  have dist : ‖x-c.base‖<c.radius := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx)
  have coord := norm_le_pi_norm (x-c.base) 0
  change |x 0-c.base 0|≤_ at coord
  have l : c.base 0-c.radius≤x 0 := by linarith [(abs_le.mp (coord.trans dist.le)).1]
  change Real.exp _*|A|≤_
  rw [mul_assoc,abs_mul (Real.exp (2*x 0)),abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)

/-- A nonzero signed density ensures both denominators of the planar row
are nonzero at that label. -/
theorem proper_denominators {s : OrbitSection} {x : P} (d : s.density x≠0) :
    s.speed x≠0 ∧ discr (s.metric x)≠0 := by
  have nz : s.speed x≠0:=by
    intro e;have zero : s.velocity x=0:=dotProduct_self_eq_zero.mp e
    exact d (by simp [OrbitSection.density,zero,dot])
  refine ⟨nz,fun z=>?_⟩
  have eq:=density_square s x nz
  rw [z,mul_zero] at eq;exact d (pow_eq_zero eq)

end
end Ericksen.Plane.Dilation
