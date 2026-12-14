import Ericksen.KillingScaleKernel

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The orbit direction and the recovered spin give independent zero-rate
Killing vectors in the original measured state. Only the first seventeen
entries of the axial field have to vanish. -/
theorem axial_kernel_pair {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {r : ℝ} (hr : r≠0)
    (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : forwardMatch f s t)
    (hz : ∀ i : Fin 17,stateField d (dot s.spin s.spin) 1 (normMark f t r) (.inl i)=0) :
    let u := chartMeridianVelocity f t f.point
    let v := principalSpinVector f.state u
    u≠0 ∧ (∀ a : ℝ,v≠a • u) ∧ killingColumns d f.state u=0 ∧ killingColumns d f.state v=0 := by
  intro u v
  have vel := chart_velocity_material_value f s t 1 one_pos pos inj push
  have nz : u≠0 := by intro h; apply off; simpa only [show chartMeridianVelocity f t f.point=u from rfl,h,Pi.zero_apply,zero_smul,Finset.sum_const_zero] using vel
  obtain ⟨orth,mag⟩ := physical_principal_spin_metric f pos inj s t u pure push vel
  have g : 0<dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (s.spin i)))
    (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have independent (a : ℝ) (eq : v=a • u) : False := by
    have h : dotProduct v v=0 := by calc
      _ = dotProduct v (a • u) := congrArg (dotProduct v) eq
      _ = 0 := by rw [dotProduct_smul,orth,smul_zero]
    exact g.ne' (mag.symm.trans h)
  exact ⟨nz,independent,actual_orbit_kill_velocity f s t pos inj push,axial_slots_kill_spin f pos inj t hr g hz⟩

/-- A physical nonzero-pressure germ with the seventeen axial state readings
zero is a regular marked cylinder, with both exact proportionality laws. -/
theorem cylinder_of_axial_slots {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {r : ℝ} (hr : r≠0)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (off : s.field f.chart.base.coords≠0) (push : forwardMatch f s t)
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (hz : ∀ i : Fin 17,stateField d (dot s.spin s.spin) 1 (normMark f t r) (.inl i)=0) :
    Nonempty (MarkedCylinder f.chart) ∧ ∃ b : ℝ,0<b ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x s.spin=b • t.spin ∧ speedSq s x=b*speedSq t (placed f.chart x) := by
  obtain ⟨nu,ind,ku,kv⟩ := axial_kernel_pair f s t pos inj hr ns ps off push hz
  exact cylinder_of_second_kernel f pos inj s t ns nt ps pt off push slope ⟨_,_,nu,ind,ku,kv⟩

/-- A measured positive radius and nonzero spin put the mark off the material axis. -/
theorem measured_rotation_off_axis (s : Generator 0) (x : V) {r : ℝ} (hr : r≠0)
    (ns : s.spin≠0) (rad : speedSq s x=r^2*dot s.spin s.spin) : s.field x≠0 := by
  intro h
  have zero : speedSq s x=0 := by simp [speedSq,h,dot]
  exact ns (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp (rad.symm.trans zero)).resolve_left (pow_ne_zero _ hr)))

/-- This original witness in the actual locus is retained by the local kernel construction. -/
theorem actual_axial_slots_cylinder {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    (hz : ∀ i : Fin 17,stateField d G 1 x (.inl i)=0) : cylinderWitnessMark d G H k l x := by
  obtain ⟨f,s,t,r,pr,ns,nt,sg,tg,ps,pt,push,rad,ks,ls,m⟩ := mem
  refine ⟨f,s,t,r,pr,ns,nt,sg,tg,ps,pt,push,rad,ks,ls,m,?_⟩
  subst G; subst x
  exact (cylinder_of_axial_slots f s t pos inj pr.ne' ns nt ps pt
    (measured_rotation_off_axis s _ pr.ne' ns rad) push (by simpa only [ks,ls] using slope) hz).1

/-- At fixed nonzero pressure data the seventeen axial slots already force
the entire radial field to vanish everywhere on the actual set. -/
theorem actual_axial_slots_radial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    (hz : ∀ i : Fin 17,stateField d G 1 x (.inl i)=0) : stateField d G 0 x=0 :=
  cylinder_witness_zero pos inj (actual_axial_slots_cylinder pos inj mem slope hz)

theorem actual_axial_zero_radial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    (hz : stateField d G 1 x=0) : stateField d G 0 x=0 :=
  actual_axial_slots_radial pos inj mem slope (fun i => congrFun hz (.inl i))

end
end Ericksen.Plane.CylinderModes
