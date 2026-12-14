import Ericksen.PolarProjectorComponents

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm

/-- The bilinear physical stress reading of the principal-line projector is exactly the
product of the two signed director readings. Either choice of director sign gives the same stress. -/
theorem rank_one_component (a u v : V) :
    dot u ((vecMulVec a a).mulVec v)=dot a u*dot a v := by
  have act : (vecMulVec a a).mulVec v=dotProduct a v • a:=by
    funext j
    simp only [mulVec,vecMulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k _;change a j*a k*v k=_;ring
  change dotProduct u _=dotProduct a u*dotProduct a v
  rw [act,dotProduct_smul,smul_eq_mul,dotProduct_comm u a,mul_comm]

/-- On the actual unit spatial section the selected projector has transverse--transverse
components of order s^(2/N) and axial--transverse components of order s^(1/N).
The bound includes every longitude, every representative and all transverse unit directions. -/
theorem unit_shell_projector_rates {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (src : c.sourceCenter=0) (U : Mat) (ort : U.transpose*U=1) {e : ℝ} (pole : e=0 ∨ e=Real.pi)
    (axial : c.material.rotation (angularSphereMap U ort (e,0)).val=0) (S : C(shellStrip,AmbientGerm (id : V→V)))
    (G : shellStrip→V) {N : ℕ} (pN : 1≤N) {i : Fin 3} {K η : ℝ} (rate : polarSpectralRates d c U 1 e S G N i K η) :
    ∃ M>0,∀ (z : shellStrip) (f : BasedFrame d),f.chart.base.coords=materialShellMark c.sourceCenter U 1 z →
      S z∈graph (placed f.chart) univ → |z.val.1-e|≤min η 1 →
      let n:=(angularSphereMap U ort (e,0)).val
      let a:=materialColumns f f.point i
      let P:=vecMulVec a a
      ∀ v w : V,dot n v=0 → dot n w=0 → ‖v‖≤1 → ‖w‖≤1 →
        |dot v (P.mulVec w)|≤M*|z.val.1-e|^(2*(N:ℝ)⁻¹) ∧ |dot n (P.mulVec w)|≤M*|z.val.1-e|^((N:ℝ)⁻¹) := by
  obtain ⟨L,pL,est⟩:=polar_transverse_readings pos inj c src U ort pole axial S G pN rate
  refine ⟨max (L*L) (3*L),lt_of_lt_of_le (mul_pos pL pL) (le_max_left ..),?_⟩
  intro z f mark rep small n a P v w hv hw pv pw
  let s:=|z.val.1-e|
  let α:=(N:ℝ)⁻¹
  have ps : 0≤s:=abs_nonneg _
  have first:=est z f mark rep small v hv pv
  have second:=est z f mark rep small w hw pw
  have unitA : dotProduct a a=1:=by
    have gr:=(radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
    rw [columns_at_mark] at gr;simpa [a,dotProduct] using gr i i
  have sizeA : ‖a‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two] using unitA)
  have sizeN : ‖n‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two,dot] using (angularSphereMap U ort (e,0)).property)
  have axialRead : |dot a n|≤3:=(material_abs_dot_bound a n).trans (by nlinarith [mul_le_mul sizeA sizeN (norm_nonneg _) zero_le_one])
  have pa : 0≤s^α:=Real.rpow_nonneg ps _
  have posN : 0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have posα : 0<α:=inv_pos.mpr posN
  have pow : s^(2*α)=(s^α)*(s^α):=by rw [two_mul,Real.rpow_add' ps (add_pos posα posα).ne']
  change |dot v ((vecMulVec a a).mulVec w)|≤_*s^(2*α) ∧ |dot n ((vecMulVec a a).mulVec w)|≤_*s^α
  rw [rank_one_component,rank_one_component,abs_mul,abs_mul,pow]
  constructor
  · calc
      _ ≤ (L*s^α)*(L*s^α):=mul_le_mul first second (abs_nonneg _) (mul_nonneg pL.le pa)
      _ = (L*L)*(s^α*s^α):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg pa pa)
  · exact (mul_le_mul axialRead second (abs_nonneg _) (by norm_num)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) pa)
end
end Ericksen.Plane.Dilation
