import Ericksen.CartesianPolarPressureLaw
import Ericksen.MaterialAdjugatePressure
import Ericksen.RealRulerTrialPressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff
local instance : NormedAddCommGroup Mat := inferInstanceAs (NormedAddCommGroup (Fin 3→V))
local instance : NormedSpace ℝ Mat := inferInstanceAs (NormedSpace ℝ (Fin 3→V))

/-- The material principal stress as a fixed polynomial in the actual right Cauchy–Green
tensor, on the entire Cartesian representative. -/
def materialProjectorStress (d : V) (F : V→V) (i : Fin 3) (x : V) : Mat :=
  principalProjector d (pullMetric F x) i

/-- The material stress polynomial is symmetric everywhere, including away from marks
where a signed principal frame has been chosen. -/
theorem material_projector_symmetric (d : V) (F : V→V) (i : Fin 3) (x : V) :
    (materialProjectorStress d F i x).transpose=materialProjectorStress d F i x := by
  have sy : (pullMetric F x).transpose=pullMetric F x:=by simp [pullMetric,transpose_mul]
  have adj : (pullMetric F x).adjugate.transpose=(pullMetric F x).adjugate:=(adjugate_transpose _).trans (congrArg Matrix.adjugate sy)
  simp [materialProjectorStress,principalProjector,transpose_add,transpose_smul,adj,sy]

/-- Every material principal stress entry is smooth throughout the source of the
physical chart. The interpolation coefficients are constant in the source coordinates. -/
theorem material_projector_smooth (d : V) (c : Chart) (i a b : Fin 3) {x : V} (hx : x∈c.source) :
    ContDiffAt ℝ ∞ (fun y=>materialProjectorStress d (placed c) i y a b) x := by
  have C : ContDiffAt ℝ ∞ (fun y=>(pullMetric (placed c) y : Fin 3→V)) x:=
    contDiffAt_pi.mpr fun j=>contDiffAt_pi.mpr fun k=>material_gram_smooth c hx j k
  have adj := (jet_stress_analytic true a b (pullMetric (placed c) x)).contDiffAt.comp x C
  unfold materialProjectorStress principalProjector
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · exact contDiffAt_const.mul (material_gram_smooth c hx a b)
    · exact contDiffAt_const.mul (show ContDiffAt ℝ ∞ (fun y=>(pullMetric (placed c) y).adjugate a b) x from adj)
  · exact contDiffAt_const

/-- Incompressibility of one physical chart supplies a local pressure for each
material principal stress from the two material Gram pressures. -/
theorem material_projector_pressure (c : Chart) (inc : incompressible c) (d : V) (i : Fin 3) :
    ∃ p : V→ℝ,pressureBalances (materialProjectorStress d (placed c) i) p c.base.coords := by
  obtain ⟨P,Q,hp,hq⟩:=paired_material_gram_pressures c inc
  have reg : ∀ᶠ y in 𝓝 c.base.coords,∀ a b,DifferentiableAt ℝ (fun z=>pullMetric (placed c) z a b) y ∧
      DifferentiableAt ℝ (fun z=>(pullMetric (placed c) z).adjugate a b) y:=by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
    exact fun a b=>⟨material_stresses_regular c false hy a b,material_stresses_regular c true hy a b⟩
  exact ⟨_,two_projector_pressure hp hq reg _ _ _⟩

/-- The right Cauchy–Green tensor at an actual marked frame is diagonal in its measured
material ruler. The ruler consists of rows, so the conjugating matrix is its transpose. -/
theorem material_mark_strain_factor {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    let A:=materialColumns f f.point
    pullMetric (placed f.chart) f.chart.base.coords=BlockStress.conjugate A.transpose (diagonal d) := by
  intro A
  let C:=pullMetric (placed f.chart) f.chart.base.coords
  have ort:=mul_eq_one_comm.mp ((gram_unit_matrix A).mp (marked_director_grams f pos inj).1)
  have comm : A*C=diagonal d*A:=by
    ext i j
    have eq:=marked_strain_components f pos inj (basisVector j) i
    change dotProduct (C.mulVec (basisVector j)) (A i)=d i*dotProduct (basisVector j) (A i) at eq
    rw [dotProduct_comm (C.mulVec _) _,dotProduct_mulVec] at eq
    simpa [dotProduct,basisVector,diagonal_mul] using eq
  change C=A.transpose*diagonal d*A.transpose.transpose
  rw [transpose_transpose,Matrix.mul_assoc,←comm,←Matrix.mul_assoc,ort,one_mul]

/-- The stress whose Cartesian pressure was constructed is precisely the dyad of the
selected unit material director at the mark, independently of its sign. -/
theorem material_projector_at_mark {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (i : Fin 3) :
    materialProjectorStress d (placed f.chart) i f.chart.base.coords=
      vecMulVec (materialColumns f f.point i) (materialColumns f f.point i) := by
  let A:=materialColumns f f.point
  have ort : A.transpose.transpose*A.transpose=1:=by simpa using (gram_unit_matrix A).mp (marked_director_grams f pos inj).1
  rw [materialProjectorStress,material_mark_strain_factor f pos inj,spectral_filter _ inj _ ort]
  ext a b
  simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,vecMulVec,A]

end
end Ericksen.Plane.Dilation
