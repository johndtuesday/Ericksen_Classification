import Ericksen.MaterialPhysicalCover
import Ericksen.MixedShellAxialReading

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At every physical mark at one positive spectrum the actual forward
derivative satisfies a single upper stretch estimate in every direction. -/
theorem marked_forward_derivative_bound {d : V} (pos : ∀ i,0<d i) :
    ∃ k>0,∀ (f : BasedFrame d) (v : V),‖fderiv ℝ (placed f.chart) f.chart.base.coords v‖≤k*‖v‖ := by
  obtain ⟨k,pk,stretch⟩ := spectral_speed_bounds d pos
  refine ⟨k,pk,?_⟩;intro f v
  let x:=inverseCoord f.chart f.point
  have base : x=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have sp:=f.frame.self_of_nhds
  have h:=(stretch (gradient f.chart.place x) (f.axes f.point) sp.2.1 sp.2.2.1 v).1
  change ‖(jac (placed f.chart) x).mulVec v‖≤_ at h
  rwa [mat_action,base] at h

/-- The Euclidean scalar product bounded using the three Cartesian coordinates
and their supremum norm. -/
theorem material_abs_dot_bound (v w : V) : |dot v w|≤3*‖v‖*‖w‖ := by
  calc
    |dot v w|≤∑ i,|v i*w i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _ : Fin 3,‖v‖*‖w‖ := Finset.sum_le_sum fun i _=>by
      rw [abs_mul];exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (abs_nonneg _) (norm_nonneg _)
    _=3*‖v‖*‖w‖ := by simp;ring

/-- The differential of the squared distance to a target center, in an
arbitrary physical source direction. -/
theorem physical_square_direction {G : V → V} (p x v : V) (df : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z=>dot (G z-p) (G z-p)) x v=2*dot (G x-p) (fderiv ℝ G x v) := by
  have h:=Tilt.dot_derivative (fun _=>v) (fun z=>G z-p) (fun z=>G z-p) (df.sub_const p) (df.sub_const p)
  change fderiv ℝ _ x v=dot (fderiv ℝ (fun z=>G z-p) x v) (G x-p)+dot (G x-p) (fderiv ℝ (fun z=>G z-p) x v) at h
  rw [(df.hasFDerivAt.sub_const p).fderiv] at h
  rw [h,show dot (fderiv ℝ G x v) (G x-p)=dot (G x-p) (fderiv ℝ G x v) from dotProduct_comm ..];ring

/-- The value and first differential of squared target radius satisfy uniform
quadratic and linear growth bounds in material radius. The constant depends
only on the spectrum and generator pair. Center matching is needed at the mark. -/
theorem physical_square_bounds {d : V} (pos : ∀ i,0<d i) (Y D : Generator 1) :
    ∃ C>0,∀ (f : BasedFrame d) (q p : V),Y.field q=0 → D.field p=0 →
      fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point →
      let x:=f.chart.base.coords; let Q:=fun z=>dot (placed f.chart z-p) (placed f.chart z-p)
      |Q x|≤C*‖x-q‖^2 ∧ ∀ v,|fderiv ℝ Q x v|≤C*‖x-q‖*‖v‖ := by
  obtain ⟨k,pk,derivBound⟩ := marked_forward_derivative_bound pos
  obtain ⟨K,pK,radii⟩ := proper_matched_radius_bounds d pos Y D
  let C:=max (3*K^2) (6*K*k)
  refine ⟨C,(by positivity : 0<3*K^2).trans_le (le_max_left ..),?_⟩
  intro f q p cen dp law x Q
  have b:=(radii f q p cen dp law).1
  constructor
  · change |dot (f.point-p) (f.point-p)|≤_
    calc
      _≤3*‖f.point-p‖*‖f.point-p‖ := material_abs_dot_bound .. 
      _≤3*(K*‖x-q‖)^2 := by nlinarith only [mul_self_le_mul_self (norm_nonneg _) b]
      _≤C*‖x-q‖^2 := by rw [mul_pow,←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  · intro v
    have df : DifferentiableAt ℝ (placed f.chart) x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
    rw [show fderiv ℝ Q x v=2*dot (f.point-p) (fderiv ℝ (placed f.chart) x v) from physical_square_direction p x v df,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have dotLe:=material_abs_dot_bound (f.point-p) (fderiv ℝ (placed f.chart) x v)
    calc
      _≤2*(3*‖f.point-p‖*‖fderiv ℝ (placed f.chart) x v‖) := by linarith only [dotLe]
      _≤2*(3*(K*‖x-q‖)*(k*‖v‖)) := by
        gcongr
        exact derivBound f v
      _=(6*K*k)*‖x-q‖*‖v‖ := by ring
      _≤_ := by gcongr;exact le_max_right .. 

end
end Ericksen.Plane.Dilation
