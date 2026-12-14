import Ericksen.SpectralMaterialEndpoint

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal

/-- Subtracting two readings of an affine proper velocity removes the
translation and leaves its fixed Cartesian linear increment. -/
theorem proper_velocity_difference (Y : Generator 1) (x y : V) :
    Y.field x-Y.field y=properIncrement Y (x-y) := by
  simp [Generator.field,properIncrement,map_sub]

/-- At a chart matching two unit-rate motions, compare the forward
derivative on the fixed terminal radial vector to the opposite terminal
radial vector. The error is linear in the two position errors. -/
theorem terminal_forward_radial_error {d : V} (pos : ∀ i,0<d i) (D Y : Generator 1) :
    ∃ C>0,∀ (q p b n : V),D.field q=0 → Y.field p=0 → D.rotation (b-q)=0 → Y.rotation (n-p)=0 →
      ∀ f : BasedFrame d,fderiv ℝ (placed f.chart) f.chart.base.coords (D.field f.chart.base.coords)=Y.field f.point →
        ‖fderiv ℝ (placed f.chart) f.chart.base.coords (b-q)-(n-p)‖≤C*(dist f.chart.base.coords b+dist f.point n) := by
  obtain ⟨k,pk,bound⟩:=marked_forward_derivative_bound pos
  let C:=k*‖properIncrement D‖+‖properIncrement Y‖+1
  refine ⟨C,by dsimp [C];positivity,fun q p b n cq cp ax ay f law=>?_⟩
  let J:=fderiv ℝ (placed f.chart) f.chart.base.coords
  have mat : D.field b=b-q:=by rw [proper_centered_velocity D q _ cq,ax,add_zero]
  have spa : Y.field n=n-p:=by rw [proper_centered_velocity Y p _ cp,ay,add_zero]
  have idn : J (b-q)-(n-p)=J (properIncrement D (b-f.chart.base.coords))+properIncrement Y (f.point-n):=by
    rw [←proper_velocity_difference,←proper_velocity_difference,map_sub J (D.field b) (D.field f.chart.base.coords),mat,spa,show J (D.field f.chart.base.coords)=_ from law];abel
  rw [idn]
  have lhs : k*‖properIncrement D‖≤C:=by dsimp [C];linarith [norm_nonneg (properIncrement Y)]
  have rhs : ‖properIncrement Y‖≤C:=by dsimp [C];nlinarith only [mul_nonneg pk.le (norm_nonneg (properIncrement D))]
  have loc : ‖b-f.chart.base.coords‖=dist f.chart.base.coords b:=(dist_eq_norm b _).symm.trans (dist_comm ..)
  calc
    _≤‖J (properIncrement D (b-f.chart.base.coords))‖+‖properIncrement Y (f.point-n)‖:=norm_add_le .. 
    _≤k*(‖properIncrement D‖*‖b-f.chart.base.coords‖)+‖properIncrement Y‖*‖f.point-n‖:=
      add_le_add ((bound _ _).trans (mul_le_mul_of_nonneg_left ((properIncrement D).le_opNorm _) pk.le)) ((properIncrement Y).le_opNorm _)
    _≤C*(dist f.chart.base.coords b+dist f.point n):=by
      rw [loc,←dist_eq_norm,←mul_assoc,mul_add];gcongr

/-- The forward and inverse derivative columns on the two *fixed*
terminal radial vectors converge with one error bound. This needs no
convergence hypothesis on the other columns or on the frame derivatives. -/
theorem terminal_paired_radial_errors {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) :
    ∃ C>0,∀ (q p b n : V),D.field q=0 → Y.field p=0 → D.rotation (b-q)=0 → Y.rotation (n-p)=0 →
      ∀ f : BasedFrame d,(∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) →
        let err:=C*(dist f.chart.base.coords b+dist f.point n)
        ‖fderiv ℝ (placed f.chart) f.chart.base.coords (b-q)-(n-p)‖≤err ∧
        ‖fderiv ℝ (inverseCoord f.chart) f.point (n-p)-(b-q)‖≤err := by
  obtain ⟨A,pA,forward⟩:=terminal_forward_radial_error pos D Y
  obtain ⟨B,_,inverse⟩:=terminal_forward_radial_error (d:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i)) Y D
  refine ⟨max A B,pA.trans_le (le_max_left ..),fun q p b n cq cp ax ay f law=>?_⟩
  obtain ⟨g,ch,src,im,_,_,push⟩:=reciprocal_physical_seed pos inj f D Y law
  have rev:=inverse p q n b cp cq ay ax g push.self_of_nhds
  have fw : placed g.chart=inverseCoord f.chart:=by rw [ch];rfl
  rw [src,im,fw,add_comm (dist f.point n)] at rev
  have ge : 0≤dist f.chart.base.coords b+dist f.point n:=add_nonneg dist_nonneg dist_nonneg
  exact ⟨(forward q p b n cq cp ax ay f law.self_of_nhds).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ge),
    rev.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ge)⟩
end
end Ericksen.Plane.Dilation
