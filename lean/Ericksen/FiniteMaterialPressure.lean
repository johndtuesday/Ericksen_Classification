import Ericksen.FinitePhysicalStrain

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The material pressure gradient computed from the placement alone. -/
def materialPressureReading (F : V→V) (y : V) : V :=
  (chartJac F y).transpose.mulVec (placementLaplacian F y)

/-- At C³ regularity the entire measured pressure gradient is C¹. -/
theorem material_reading_one {F : V→V} {x : V} (sf : ContDiffAt ℝ 3 F x) (j : Fin 3) :
    ContDiffAt ℝ 1 (fun y=>materialPressureReading F y j) x := by
  have first (i k : Fin 3) : ContDiffAt ℝ 2 (partialD k (fun y=>F y i)) x :=
    ((contDiffAt_pi.mp sf i).fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  have lap (i : Fin 3) : ContDiffAt ℝ 1 (fun y=>placementLaplacian F y i) x :=
    ContDiffAt.sum fun k _=>((first i k).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  exact ContDiffAt.sum (s:=Finset.univ) fun i _=>((first i j).of_le (by decide)).mul (lap i)

/-- The actual balancing pressure pulls back to the measured gradient
on a material germ. Initially the pressure is only differentiable there. -/
theorem finite_material_differential (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (vol : ∀ᶠ y in 𝓝 x,(chartJac e y).det=1)
    {p : V→ℝ} (bal : pressureBalances (finiteSpatialStrain e) p (e x)) :
    ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (p ∘ e) y ∧
      ∀ v,fderiv ℝ (p ∘ e) y v=∑ j,v j*materialPressureReading e y j := by
  filter_upwards [sf.eventually (by decide),vol.eventually_nhds,e.open_source.mem_nhds hx,
    sf.continuousAt.tendsto.eventually bal] with y s vy hy h
  have df:=s.differentiableAt (by decide)
  have lap:=finite_piola_laplacian e hy s vy
  have comp:=h.1.hasFDerivAt.comp y df.hasFDerivAt
  refine ⟨comp.differentiableAt,fun v=>?_⟩
  rw [comp.fderiv,ContinuousLinearMap.comp_apply]
  have form (u : V) : fderiv ℝ p (e y) u=dot u (placementLaplacian e y) := by
    conv_lhs => rw [←basis_sum u]
    simp only [map_sum,map_smul,smul_eq_mul,←h.2,lap,dot]
  rw [form,←mat_action,←chartJac_eq df]
  simp only [materialPressureReading,mulVec,dotProduct,dot,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _;ring

/-- The differentiable balancing pressure becomes C² after composition
with a C³ placement, and both mixed equations hold on a full germ. -/
theorem finite_physical_mixed_data (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (vol : ∀ᶠ y in 𝓝 x,(chartJac e y).det=1)
    {p : V→ℝ} (bal : pressureBalances (finiteSpatialStrain e) p (e x)) :
    ContDiffAt ℝ 2 (p ∘ e) x ∧ ∀ᶠ y in 𝓝 x,
      mixedResidual (chartJac e y) (placementLaplacian e y) (fun j=>partialD j (p ∘ e) y)=(0,0) := by
  have law:=finite_material_differential e hx sf vol bal
  let Z:=fun y=>∑ j,materialPressureReading e y j • (ContinuousLinearMap.proj j : V→L[ℝ]ℝ)
  have sm : ContDiffAt ℝ 1 Z x := ContDiffAt.sum fun j _=>(material_reading_one sf j).smul contDiffAt_const
  constructor
  · apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨Z,⟨_,?_,fun _ hy=>hy⟩,sm⟩
    filter_upwards [law] with y h
    apply h.1.hasFDerivAt.congr_fderiv;ext v
    rw [h.2];simp [Z,ContinuousLinearMap.sum_apply,mul_comm]
  · filter_upwards [vol,law] with y d h
    have grad : (fun j=>partialD j (p ∘ e) y)=materialPressureReading e y := by
      funext j; simp [partialD,h.2,basisVector]
    unfold mixedResidual
    rw [grad,materialPressureReading,mulVec_mulVec,←transpose_mul,mul_adjugate,d,one_smul,transpose_one,
      one_mulVec,sub_self,sub_self]

end
end Ericksen.Variable
