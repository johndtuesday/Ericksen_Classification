import Ericksen.CylinderOrbitRows
import Ericksen.ConstantTilt

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian Frame

/-- Frobenius squared reading in the manuscript's physical orthonormal frame. -/
theorem squared_eq_trace (M : Mat) : squaredReading M=tr (M*M.transpose) := by
  simp [squaredReading,tr,Matrix.mul_apply,Fintype.sum_prod_type,pow_two]

theorem trace_orthogonal (Q M : Mat) (unit : Q.transpose*Q=1) :
    tr (BlockStress.conjugate Q M)=tr M := by
  change Matrix.trace (Q*M*Q.transpose)=_
  rw [trace_mul_cycle,unit,one_mul]; rfl

theorem squared_orthogonal (Q M : Mat) (unit : Q.transpose*Q=1) :
    squaredReading (BlockStress.conjugate Q M)=squaredReading M := by
  rw [squared_eq_trace,squared_eq_trace,← trace_orthogonal Q (M*M.transpose) unit]
  congr 1
  simp only [BlockStress.conjugate,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Q.transpose Q,unit,one_mul]

/-- The trace and sum of squared entries are fixed in every physical
orthonormal frame in which the material Gram has the specified spectrum. -/
theorem readings_of_spectrum {M H O R : Mat} {d : Vec 3} (unitO : O.transpose*O=1)
    (unitR : R.transpose*R=1) (spec : M=BlockStress.conjugate O (diagonal d))
    (frame : M=BlockStress.conjugate R H) :
    tr H=tr (diagonal d) ∧ squaredReading H=squaredReading (diagonal d) := by
  exact ⟨(trace_orthogonal R H unitR).symm.trans (frame.symm.trans spec ▸ trace_orthogonal O _ unitO),
    (squared_orthogonal R H unitR).symm.trans (frame.symm.trans spec ▸ squared_orthogonal O _ unitO)⟩

/-- The two scalar readings used by the orbit proof. -/
def fixedReadings (c : Chart) (L S : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 c.base.coords,tr (pullMetric (placed c) x)=L ∧ squaredReading (pullMetric (placed c) x)=S

theorem fixedReadings_of_spectrum (c : Chart) (d : Vec 3)
    (spec : ∀ᶠ x in 𝓝 c.base.coords,∃ O : Mat,O.transpose*O=1 ∧
      pullMetric (placed c) x=BlockStress.conjugate O (diagonal d)) :
    fixedReadings c (tr (diagonal d)) (squaredReading (diagonal d)) := by
  filter_upwards [spec] with x ⟨O,u,e⟩; rw [e]; exact ⟨trace_orthogonal _ _ u,squared_orthogonal _ _ u⟩

/-- In dimension three the material trace pair fixes the squared reading
of the symmetric Gram tensor, without choosing eigenvectors. -/
theorem fixedReadings_of_tracePair (c : Chart) (L B : ℝ)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B]) :
    fixedReadings c L (L^2-2*B) := by
  filter_upwards [pair] with x e
  let H := pullMetric (placed c) x
  have t : tr H=L := congrFun e 0
  have a : tr H.adjugate=B := congrFun e 1
  have sym (i j) : H i j=H j i := pullMetric_symmetric _ _ i j
  refine ⟨t,?_⟩; change squaredReading H=_
  rw [← t,← a]
  simp [squaredReading,Fintype.sum_prod_type,tr,Fin.sum_univ_three,adjugate_fin_three,sym 1 0,sym 2 0,sym 2 1]
  ring

/-- The final tensor-to-placement step for Cartesian planar source orbits,
allowing the transverse coordinate of the marked point to be zero. -/
theorem affine_of_planar_rows (c : Chart) (s : V → ℝ) (H : ℝ → Mat) (b m : Mat) {S : ℝ}
    (cont : ContinuousAt s c.base.coords)
    (measure : pullMetric (placed c) =ᶠ[𝓝 c.base.coords] H ∘ s)
    (shape : ∀ᶠ r in 𝓝 (s c.base.coords),∀ i j,H r i j=b i j + m i j*r)
    (fixed : ∀ᶠ r in 𝓝 (s c.base.coords),squaredReading (H r)=S) : affinePositive c := by
  let read := fun (A : Mat) (i : Fin 3 × Fin 3) => A i.1 i.2
  have eq : ∀ᶠ r in 𝓝 (s c.base.coords),∑ i,(read b i+read m i*r)^2=S := by
    filter_upwards [shape,fixed] with r h e; simpa only [squaredReading,read,h] using e
  have slopes := planar_slopes_vanish (read b) (read m) eq
  apply affine_of_constant_gram c (M := b)
  filter_upwards [measure,cont.tendsto.eventually shape] with x h sh
  ext i j
  rw [h]; change H (s x) i j=b i j
  have zero : m i j=0 := slopes (i,j)
  simp [sh,zero]

/-- A zero pair of axial cross-readings gives a principal source translation
for the actual placement, in any orthonormal frame fixing its axial vector. -/
theorem principal_of_axial_reading (c : Chart) {x : V} (hx : x∈c.source)
    (R H : Mat) (unit : R.transpose*R=1)
    (fixAxis : R.mulVec (basisVector 2)=basisVector 2)
    (measured : pullMetric (placed c) x=BlockStress.conjugate R H)
    (hz : H 0 2=0 ∧ H 1 2=0) : principalSource c x (basisVector 2) := by
  let u : V := basisVector 2
  have back : R.transpose.mulVec u=u := by
    calc
      R.transpose.mulVec u=R.transpose.mulVec (R.mulVec u) := congrArg _ fixAxis.symm
      _ = u := by rw [mulVec_mulVec,unit,one_mulVec]
  have col : H.mulVec u=H 2 2 • u := by
    funext i; fin_cases i <;> simp [u,basisVector,mulVec,dotProduct,hz.1,hz.2]
  have axis : (pullMetric (placed c) x).mulVec u=H 2 2 • u := by
    rw [measured,BlockStress.conjugate,← mulVec_mulVec,← mulVec_mulVec,back,col,mulVec_smul,fixAxis]
  have df : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  let J := jac (placed c) x
  change (pullMetric (placed c) x).mulVec u=_ at axis
  unfold pullMetric at axis
  rw [chartJac_eq df,← mulVec_mulVec] at axis
  refine ⟨H 2 2,fun w => ?_⟩
  change dotProduct (J.mulVec u) (J.mulVec w)=_
  rw [dotProduct_mulVec,← mulVec_transpose]
  change dotProduct ((jac (placed c) x).transpose.mulVec ((jac (placed c) x).mulVec u)) w=_
  rw [axis,smul_dotProduct]; rfl

/-- The cylindrical force laws and the affine orbit block imply that the
axis of an actual marked placement is principal. -/
theorem principal_of_cylindrical_orbit (c : Chart) {x : V} (hx : x∈c.source)
    (H : ℝ → Tensor) (R : Mat) (U V₀ : ℝ → ℝ) (o L S P Q a b c₀ d e f : ℝ) (ho : 0<o)
    (unit : R.transpose*R=1) (axis : R.mulVec (basisVector 2)=basisVector 2)
    (read : pullMetric (placed c) x=BlockStress.conjugate R (H o))
    (shape : ∀ᶠ r in 𝓝 o,let A := (a+b*r^2)/r^2; let M := (c₀+d*r^2)/r; let D := e+f*r^2
      H r=symTensor (L-A-D) (U r) (V₀ r) A M D)
    (force : ∀ᶠ r in 𝓝 o,DifferentiableAt ℝ U r ∧ DifferentiableAt ℝ V₀ r ∧
      r*deriv U r+2*U r=P ∧ deriv V₀ r+V₀ r/r=Q)
    (fixed : ∀ᶠ r in 𝓝 o,squaredReading (H r)=S) : principalSource c x (basisVector 2) := by
  apply principal_of_axial_reading c hx R (H o) unit axis read
  rw [(cylindrical_orbit_rigidity H U V₀ o L S P Q a b c₀ d e f ho shape force fixed).self_of_nhds]
  exact ⟨rfl,rfl⟩

end
end Ericksen.OrbitPair
