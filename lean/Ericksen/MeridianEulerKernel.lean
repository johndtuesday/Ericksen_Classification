import Ericksen.AxialKernelCylinder
import Ericksen.PhysicalEulerRank

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The seventeen state rows of the normalized radial field consist of a
spatial determining column and one copy of the weighted Euler column. -/
theorem radial_state_euler_column (d : V) (G : ℝ) (S : Vec 17) (u : V) (j : Fin 17) :
    stateField d G 0 (Sum.elim S u) (.inl j) =
      killingColumns d S (fun i => -G⁻¹ * crossProduct (principalSpinVector S u) u i) j + euler S j := by
  change polynomialVelocity (normalizedRadialPoly d G) _ _ = _
  rw [normalized_radial_evaluation]
  simp only [Sum.elim_inl,lifted_frame_poly_state]
  change _ = motionColumns d S (Fin.snoc _ 0) j + _
  simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero,euler]

/-- Undo radius normalization on a kernel equation with arbitrary prescribed
rate. The spatial coefficients acquire the physical radius, the rate is fixed. -/
theorem unscale_meridian_euler_kernel {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {r : ℝ} (hr : r≠0) (v : V) (a : ℝ)
    (eq : killingColumns d (dilation r f.state) v + a • euler (dilation r f.state)=0) :
    motionColumns d f.state (Fin.snoc (r • v) a)=0 := by
  obtain ⟨_,m,_,_,sys⟩ := f.system pos inj
  have rows := scaled_killing_rows sys m hr (r • v)
  have unit : (fun i => (r • v) i/r)=v := by ext i; simp [mul_div_cancel_left₀,hr]
  rw [unit] at rows
  change killingColumns d (dilation r f.state) v=dilation r (killingColumns d f.state (r • v)) at rows
  rw [rows] at eq
  funext j
  have col := congrFun eq j
  change r^Frame.weight j * killingColumns d f.state (r • v) j + a * ((Frame.weight j:ℝ)*(r^Frame.weight j * f.state j))=0 at col
  have raw : killingColumns d f.state (r • v) j+a*(Frame.weight j:ℝ)*f.state j=0 :=
    (mul_eq_zero.mp (show r^Frame.weight j * (killingColumns d f.state (r • v) j+a*(Frame.weight j:ℝ)*f.state j)=0 by
      linear_combination col)).resolve_left (pow_ne_zero _ hr)
  change motionColumns d f.state (Fin.snoc (r • v) 0) j + _ = _ at raw
  simpa only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero] using raw

/-- A dependence R + q Z in the seventeen state slots gives actual matched
Cartesian similarities of rate one, on the original germ at its measured radius. -/
theorem meridian_pencil_matched_similarity {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (t : Generator 0) {G r : ℝ} (hr : r≠0) (q : ℝ)
    (rel : ∀ j : Fin 17,stateField d G 0 (normMark f t r) (.inl j)+q*stateField d G 1 (normMark f t r) (.inl j)=0) :
    ∃ D E : Generator 1,∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x) := by
  let S := dilation r f.state
  let u := fun i => chartMeridianVelocity f t f.point i/r
  let A : V := fun i => -G⁻¹ * crossProduct (principalSpinVector S u) u i
  let C := (Real.sqrt G)⁻¹ • principalSpinVector S u
  have eq : killingColumns d S (A + q • C)+(1:ℝ) • euler S=0 := by
    rw [map_add,map_smul,one_smul]
    funext j
    have h := rel j
    rw [show normMark f t r = Sum.elim S u from rfl,radial_state_euler_column] at h
    change killingColumns d S A j + euler S j + q*polynomialVelocity (normalizedAxialPoly d (Real.sqrt G)) _ _=0 at h
    rw [physical_axial_state_columns] at h
    change killingColumns d S A j + q*killingColumns d S C j + euler S j=0
    linarith only [h]
  obtain ⟨D,E,_,matchLaw⟩ := paired_similarity_of_measured_kernel f pos inj _ 1
    (unscale_meridian_euler_kernel f pos inj hr _ 1 eq)
  exact ⟨D,E,matchLaw⟩

end
end Ericksen.Plane.CylinderModes
