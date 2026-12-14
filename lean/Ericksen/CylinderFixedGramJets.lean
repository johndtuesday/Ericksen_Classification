import Ericksen.CylinderMovingGramGerm
import Ericksen.UnitSpinBasisTransport
import Ericksen.FixedTriadWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open scoped ContDiff
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Rotation taking the marked radial axis to the radial axis at a Cartesian
displacement from a unit-radius mark. The axial coordinate has no effect. -/
def unitCylinderOrientation (ξ : V) : Mat :=
  let x := 1+ξ 0
  let y := ξ 1
  let r := Real.sqrt (x^2+y^2)
  !![x/r,-(y/r),0;y/r,x/r,0;0,0,1]

/-- The fixed-coordinate strain profile determined by one marked cylindrical block. -/
def unitCylinderGram (M : Mat) (ξ : V) : Mat := BlockStress.conjugate (unitCylinderOrientation ξ) M

/-- An arbitrary fixed Cartesian word in a unit cylinder's canonical profile. -/
def unitCylinderGramJet (M : Mat) (w : List (Fin 3)) (i j : Fin 3) : ℝ :=
  rulerWord basisVector (fun ξ => unitCylinderGram M ξ i j) w 0

/-- At a positive polar displacement, the Cartesian formula for the orientation
recovers the full signed rotation through the polar longitude. -/
theorem unit_orientation_on_polar (q : V) (pr : 0<q 0) :
    unitCylinderOrientation (unitPolarOffset q)=F3.rotation (q 1) := by
  have h0 : 1+unitPolarOffset q 0=q 0*Real.cos (q 1) := by simp [unitPolarOffset,F3.source,cyl,basisVector]
  have h1 : unitPolarOffset q 1=q 0*Real.sin (q 1) := by simp [unitPolarOffset,F3.source,cyl,basisVector]
  have rad : Real.sqrt ((q 0*Real.cos (q 1))^2+(q 0*Real.sin (q 1))^2)=q 0 := by
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq pr.le]
  simp [unitCylinderOrientation,h0,h1,rad,F3.rotation,pr.ne']

/-- A change of row directions conjugates the actual material Gram tensor,
for any Cartesian derivative and any two real row matrices. -/
theorem source_gram_change_ruler {d : V} (f : BasedFrame d) (A D : Mat) (y : V) :
    (fun i j => sourceGram f (A*D) y i j)=
      BlockStress.conjugate A (fun i j => sourceGram f D y i j) := by
  let L := fderiv ℝ (placed f.chart) y
  have rows (i : Fin 3) : (A*D) i=∑ h,A i h • D h := by
    ext j;simp [Matrix.mul_apply,Finset.sum_apply]
  ext i j
  change (L ((A*D) i)) ⬝ᵥ (L ((A*D) j))=_
  simp only [rows,map_sum,map_add,map_smul,BlockStress.conjugate,mul_apply,transpose_apply,sourceGram,
    Fin.sum_univ_three,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  dsimp [L]
  ring

/-- The actual Cartesian material Gram of a unit-radius marked pure cylinder,
in one fixed physical ruler, equals the conjugated marked block throughout a
neighborhood. The ruler is held fixed as the Cartesian displacement varies. -/
theorem cylinder_fixed_gram_germ {d : V} (m : RotationMark d) (c : MarkedCylinder m.frame.chart)
    (unit : speedSq m.source m.frame.chart.base.coords=dot m.source.spin m.source.spin) :
    let x := m.frame.chart.base.coords
    let D := screwBasis m.source (m.source.field x)
    (fun ξ => fun i j => sourceGram m.frame D (rulerPoint x 1 D ξ) i j)=ᶠ[𝓝 0]
      unitCylinderGram (physicalScrewGram m.frame m.source 1) := by
  intro x D
  let s := m.source
  let q0 : V := ![1,0,0]
  have pq : 0<q0 0 := by norm_num [q0]
  have zero : F3.source q0=basisVector 0 := by
    ext i;fin_cases i <;> simp [q0,F3.source,cyl,basisVector]
  have chart : map unitPolarOffset (𝓝 q0)=𝓝 0 := by
    rw [show unitPolarOffset=(fun a : V => a+(-basisVector 0)) ∘ F3.source by
      funext a;simp [unitPolarOffset,sub_eq_add_neg],←Filter.map_map,F3.source_map_nhds q0 pq,
      map_add_right_nhds,zero,add_neg_cancel]
  have rad0 : pureSourceRadius s x=1 := pure_source_radius_readback _ m.sourceSpin one_pos (by simpa using unit)
  have base : movingPureGram m.frame s x=physicalScrewGram m.frame s 1 := by
    unfold movingPureGram physicalScrewGram;rw [rad0]
  have nearby : Tendsto (fun q => rulerPoint x 1 D (unitPolarOffset q)) (𝓝 q0) (𝓝 x) := by
    have hp : Continuous (rulerPoint x 1 D) := by unfold rulerPoint;fun_prop
    have tr : Tendsto unitPolarOffset (𝓝 q0) (𝓝 0) := chart.le
    exact (ruler_point_zero x 1 D ▸ hp.continuousAt.tendsto).comp tr
  rw [←chart]
  apply Filter.eventually_map.mpr
  have pos : ∀ᶠ q : V in 𝓝 q0,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds pq
  filter_upwards [pos,nearby.eventually (cylinder_moving_gram_germ m c)] with q pr gram
  let R := F3.rotation (q 1)
  let y := rulerPoint x 1 D (unitPolarOffset q)
  let M := physicalScrewGram m.frame s 1
  have radius : pureSourceRadius s y=q 0 := pure_source_radius_readback _ m.sourceSpin pr
    (unit_spin_offset_speed s x m.sourceSpin m.sourcePure unit q)
  have turn : screwBasis s (screwTangentialVelocity s y (q 0))=R.transpose*D :=
    unit_spin_offset_basis s x m.sourceSpin m.sourcePure q pr
  change movingPureGram m.frame s y=movingPureGram m.frame s x at gram
  rw [base] at gram
  unfold movingPureGram at gram
  rw [radius,turn] at gram
  have orth : R*R.transpose=1 := mul_eq_one_comm.mp (F3.rotation_transpose_mul (q 1))
  have toFixed : R*(R.transpose*D)=D := by rw [←mul_assoc,orth,one_mul]
  change (fun i j => sourceGram m.frame D y i j)=unitCylinderGram M (unitPolarOffset q)
  unfold unitCylinderGram
  rw [unit_orientation_on_polar q pr]
  change (fun i j => sourceGram m.frame (R.transpose*D) y i j)=M at gram
  rw [←gram]
  simpa only [toFixed] using source_gram_change_ruler m.frame R (R.transpose*D) y

/-- Every ordered Cartesian derivative in the fixed physical ruler at a
unit-radius marked pure cylinder is determined by its one marked strain matrix. -/
theorem cylinder_fixed_cartesian_words {d : V} (m : RotationMark d) (c : MarkedCylinder m.frame.chart)
    (unit : speedSq m.source m.frame.chart.base.coords=dot m.source.spin m.source.spin)
    (w : List (Fin 3)) (i j : Fin 3) :
    let x := m.frame.chart.base.coords
    let D := screwBasis m.source (m.source.field x)
    rulerWord D (fun y => sourceGram m.frame D y i j) w x=
      unitCylinderGramJet (physicalScrewGram m.frame m.source 1) w i j := by
  intro x D
  let T := fun y => sourceGram m.frame D y i j
  have smooth : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ T y := by
    filter_upwards [m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase] with y hy
    exact source_word_smooth m.frame D hy [] i j
  have changeRule := ruler_word_rescale x 1 D T smooth w
  simp only [one_pow,one_mul] at changeRule
  rw [←changeRule]
  apply (cart_word_congr (fun a _ => basisVector a) _ w).self_of_nhds
  filter_upwards [cylinder_fixed_gram_germ m c unit] with ξ h
  exact congrFun (congrFun h i) j

end
end Ericksen.Plane.CylinderModes
