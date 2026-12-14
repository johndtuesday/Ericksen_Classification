import Ericksen.PhysicalCylinderReduction

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- Killing kernels of a measured frame are independent of its positive length unit. -/
theorem measured_kernel_scale_iff {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {r : ℝ} (hr : r≠0) (v : V) :
    killingColumns d (dilation r f.state) v=0 ↔ killingColumns d f.state v=0 := by
  obtain ⟨_,m,_,_,sys⟩ := f.system pos inj
  have eq := scaled_killing_rows sys m hr v
  rw [show (fun i => v i/r)=r⁻¹ • v by ext i; simp [div_eq_mul_inv,mul_comm]] at eq
  change killingColumns d (dilation r f.state) (r⁻¹ • v)=dilation r (killingColumns d f.state v) at eq
  rw [map_smul] at eq
  have kernel (w : Vec 17) : dilation r w=0 ↔ w=0 := by
    constructor
    · intro h; funext i
      exact (mul_eq_zero.mp (congrFun h i)).resolve_left (pow_ne_zero _ hr)
    · rintro rfl; ext i; simp [dilation]
  have iff : r⁻¹ • killingColumns d (dilation r f.state) v=0 ↔ killingColumns d f.state v=0 := by rw [eq]; exact kernel _
  simpa [smul_eq_zero,hr] using iff

/-- Spin read in the principal frame is invariant under simultaneous state and velocity normalization. -/
theorem principal_spin_change_unit (S : Vec 17) (u : V) {r : ℝ} (hr : r≠0) :
    principalSpinVector (dilation r S) (fun i => u i/r)=principalSpinVector S u := by
  have scale : brackets (dilation r S)=r • brackets S := by ext i; simp [brackets,dilation,Frame.weight,into17,into15]
  have entry (j k : Fin 3) : principalSpinEntry (dilation r S) (fun i => u i/r) j k=principalSpinEntry S u j k := by
    simp only [principalSpinEntry,scale,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; field_simp <;> ring
  simp [principalSpinVector,entry]

/-- Vanishing of just the seventeen state coordinates of the normalized axial
field puts its recovered spin direction in the original physical Killing kernel. -/
theorem axial_slots_kill_spin {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (t : Generator 0) {r G : ℝ} (hr : r≠0) (hG : 0<G)
    (hz : ∀ i : Fin 17,stateField d G 1 (normMark f t r) (.inl i)=0) :
    killingColumns d f.state (principalSpinVector f.state (chartMeridianVelocity f t f.point))=0 := by
  let u := chartMeridianVelocity f t f.point
  have h : killingColumns d (dilation r f.state) ((Real.sqrt G)⁻¹ • principalSpinVector (dilation r f.state) (fun i => u i/r))=0 := by
    funext i
    exact (physical_axial_state_columns d _ _ _ i).symm.trans (hz i)
  rw [principal_spin_change_unit _ _ hr,map_smul,smul_eq_zero] at h
  exact (measured_kernel_scale_iff f pos inj hr _).mp (h.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hG).ne'))

/-- The other member of the kernel is the measured orbital velocity, in the same unscaled frame. -/
theorem actual_orbit_kill_velocity {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    killingColumns d f.state (chartMeridianVelocity f t f.point)=0 := by
  have h := physical_meridian_killing_kernel f s t _ 1 one_pos pos inj push
    (chart_velocity_material_value f s t 1 one_pos pos inj push)
  simpa only [div_one,show dilation 1 f.state=f.state by ext i; simp [dilation]] using h

end
end Ericksen.Plane.CylinderModes
