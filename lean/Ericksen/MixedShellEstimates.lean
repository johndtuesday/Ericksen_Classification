import Ericksen.MixedPhysicalJetBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A physical shell profile has its two first derivatives in the rotated
meridional and azimuthal directions. The second direction carries the
actual sine of colatitude before any norm estimate is taken. -/
theorem shell_profile_first_rows (Q : V → ℝ) (q : V) (U : Mat) (r θ φ : ℝ)
    (reg : ContDiffAt ℝ 2 Q (shellPoint q U r θ φ)) :
    let B:=fun i=>r • U.mulVec (polarDirections θ φ i)
    let x:=shellPoint q U r θ φ; let a:=shellProfile Q q U r
    deriv (fun s=>a s φ) θ=(r^2)⁻¹*fderiv ℝ Q x (B 1) ∧
    deriv (a θ) φ=(r^2)⁻¹*(Real.sin θ*fderiv ℝ Q x (B 2)) := by
  let L:=r • Cartesian.linear U
  have eq (s t : ℝ) : shellPoint q U r s t=q+L (polarDirections s t 0) := by simp [shellPoint,L,Cartesian.linear_apply]
  rw [eq] at reg
  have a:=(shell_meridian_derivatives Q q L θ φ reg).1
  have b:=(shell_azimuth_derivatives Q q L θ φ reg).1
  dsimp only
  unfold shellProfile
  simp_rw [eq]
  rw [deriv_const_mul_field,deriv_const_mul_field,a,b]
  simp only [map_smul,L,ContinuousLinearMap.smul_apply,Cartesian.linear_apply,smul_eq_mul,and_self]

/-- Quadratic-radius growth and its scaled first-jet bound give one bound for
the normalized shell value and both angular derivatives for every r>0. -/
theorem shell_profile_uniform_estimate (Q : V → ℝ) (q : V) (U : Mat) {r θ φ C : ℝ}
    (ort : U.transpose*U=1) (hr : 0<r) (hc : 0≤C) (hs : 0≤Real.sin θ)
    (reg : ContDiffAt ℝ 2 Q (shellPoint q U r θ φ))
    (bound : let x:=shellPoint q U r θ φ; |Q x|≤C*‖x-q‖^2 ∧
      ∀ v,|fderiv ℝ Q x v|≤C*‖x-q‖*‖v‖) :
    let a:=shellProfile Q q U r
    |a θ φ|≤C ∧ |deriv (fun s=>a s φ) θ|≤C ∧ |deriv (a θ) φ|≤C*Real.sin θ := by
  let x:=shellPoint q U r θ φ; let E:=fun i=>U.mulVec (polarDirections θ φ i)
  have ortE:=polar_directions_orthogonal U ort θ φ
  have small (i : Fin 3) : ‖r • E i‖≤r := by
    have sq : dot (E i) (E i)=1 := by simpa using sphere_row_dot ortE i i
    have le : ‖E i‖≤1 := norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using sq)
    rw [norm_smul,Real.norm_of_nonneg hr.le];exact mul_le_of_le_one_right hr.le le
  have dx : ‖x-q‖≤r := by simpa [x,shellPoint,E] using small 0
  have value : |Q x|≤C*r^2 := bound.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dx _) hc)
  have slope (i : Fin 3) : |fderiv ℝ Q x (r • E i)|≤C*r^2 := by
    apply (bound.2 _).trans
    rw [pow_two,←mul_assoc];gcongr
    exact small i
  have normed {a : ℝ} (h : |a|≤C*r^2) : |(r^2)⁻¹*a|≤C := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),←div_eq_inv_mul]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr h
  have rows:=shell_profile_first_rows Q q U r θ φ reg
  refine ⟨normed value,rows.1 ▸ normed (slope 1),?_⟩
  dsimp only;rw [rows.2,show ∀ v : ℝ,(r^2)⁻¹*(Real.sin θ*v)=((r^2)⁻¹*v)*Real.sin θ from fun v=>by ring,
    abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_right (normed (slope 2)) hs

/-- For the fixed spectrum and proper pair, the same C bounds all realized
normalized squared-radius profiles, for every ruler, radius and longitude. -/
theorem physical_mixed_shell_estimates {d} (pos : ∀ i,0<d i) (Y D : Generator 1) :
    ∃ C>0,∀ (f : BasedFrame d) (q p : V) (U : Mat) (r θ φ : ℝ),Y.field q=0 → D.field p=0 →
      U.transpose*U=1 → 0<r → 0≤Real.sin θ → f.chart.base.coords=shellPoint q U r θ φ →
      fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point →
      let a:=shellProfile (fun y=>dot (placed f.chart y-p) (placed f.chart y-p)) q U r
      |a θ φ|≤C ∧ |deriv (fun s=>a s φ) θ|≤C ∧ |deriv (a θ) φ|≤C*Real.sin θ := by
  obtain ⟨C,pc,jet⟩ := physical_square_bounds pos Y D
  refine ⟨C,pc,?_⟩
  intro f q p U r θ φ cen dp ort hr hs mark match_
  have smooth := squared_radius_regular (placed f.chart) f.chart.base.coords p
    ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide))
  exact shell_profile_uniform_estimate _ q U ort hr pc.le hs (mark ▸ smooth) (mark ▸ jet f q p cen dp match_)

end
end Ericksen.Plane.Dilation
