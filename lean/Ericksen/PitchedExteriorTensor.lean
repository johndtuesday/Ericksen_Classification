import Ericksen.PitchedFrameReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- Analyticity of the drift-corrected tensor as a function of the 22 ambient
readings. The two orientation branches have fixed real sign parameter σ. -/
theorem screw_tensor_reading_analytic (d : V) (G σ : ℝ) (i j : Fin 3) (x) :
    AnalyticAt ℝ (fun z=>screwTensorReading d G σ z i j) x := by
  have core : AnalyticAt ℝ (fun z : AugmentedIndex ⊕ Fin 2 → ℝ=>fun i : AugmentedIndex=>z (.inl i)) x :=
    AnalyticAt.pi fun i=>(ContinuousLinearMap.proj (Sum.inl i : AugmentedIndex ⊕ Fin 2) :
      (AugmentedIndex ⊕ Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt _
  have raw (a b : Fin 3) := (scalar_poly_analytic (basisPoly G a b) _).comp core
  have pitch := (ContinuousLinearMap.proj (Sum.inr 0 : AugmentedIndex ⊕ Fin 2) :
    (AugmentedIndex ⊕ Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt x
  have reg (a b : Fin 3) : AnalyticAt ℝ (fun z=>screwDirectorReading G σ z a b) x := by
    fin_cases a
    · exact raw 0 b
    · simpa only [div_eq_mul_inv] using (raw 1 b).sub ((pitch.mul (analyticAt_const (v:=(Real.sqrt G)⁻¹))).mul (analyticAt_const.mul (raw 2 b)))
    · exact analyticAt_const.mul (raw 2 b)
  exact Finset.univ.analyticAt_sum fun a _=>(analyticAt_const.mul (reg i a)).mul (reg j a)

/-- Rotating the recovered tensor back to the original Cartesian coordinates
gives the material Gram of the actual placement at the mark. -/
theorem screw_state_cartesian_gram {d : V} (f : BasedFrame d) (s t : Generator 0) {c : V} {r : ℝ}
    (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (push : forwardMatch f s t)
    (axis : s.rotation (s.field c)=0) (rad : orbitRadiusSq s c f.chart.base.coords=r^2) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    let T := screwTensorReading d (dot s.spin s.spin) (signedRulerVolume (radiusRulers f r 0).2.2.1)
      (screwStateMark f s t r)
    pullMetric (placed f.chart) f.chart.base.coords=D.transpose*T*D := by
  intro D T
  let x := f.chart.base.coords
  let J := jac (placed f.chart) x
  have h : T=(J*D.transpose).transpose*(J*D.transpose) := by
    rw [show T=physicalScrewGram f s r from screw_tensor_reading_at_mark f s t pr pos inj ss push]
    ext i j
    change dotProduct (fderiv ℝ (placed f.chart) x (D i)) (fderiv ℝ (placed f.chart) x (D j))=_
    simp only [←mat_action,mul_apply,transpose_apply,dotProduct,mulVec,J]
  have unit : D.transpose*D=1 := mul_eq_one_comm.mp (physical_screw_basis_proper s ss axis pr rad).1
  have df : DifferentiableAt ℝ (placed f.chart) f.chart.base.coords := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  rw [pullMetric,chartJac_eq df,h,transpose_mul,transpose_transpose]
  change J.transpose*J=D.transpose*(D*J.transpose*(J*D.transpose))*D
  simp only [Matrix.mul_assoc,unit,mul_one]
  rw [←Matrix.mul_assoc D.transpose D,unit,one_mul]

/-- At all sufficiently exterior target radii, every actual representative
has the same state tensor reading as the continued Gram map. The cutoff is
uniform in height and independent of the representative's ruler sign. -/
theorem exterior_screw_state_tensor {d : V} {f : BasedFrame d} {s t : Generator 0} {r : ℝ}
    {c : V} {m : PhysicalMeridian t c f.point} {base : r<m.radius} (A : PhysicalScrewTail f s t m base)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (ts : t.spin≠0)
    (axis : t.rotation (t.field c)=0) :
    ∃ B : ℝ,∀ u h,ExteriorWitness f s t m A.sectionMap u h → B<u.val 0 →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      A.gramMap u=screwTensorReading d (dot s.spin s.spin) (signedRulerVolume (radiusRulers h δ 0).2.2.1)
        (screwStateMark h s t δ) := by
  obtain ⟨B,cap⟩ := target_radius_from_source_cap (r:=r) f pos s t ss ts axis A.center m 1
  refine ⟨B,fun u h witness far=>?_⟩
  intro δ
  have large : 1<δ := lt_of_not_ge fun le=>(not_le_of_gt far) (cap u h witness.1 witness.2.1 le)
  rw [screw_tensor_reading_at_mark h s t (zero_lt_one.trans large) pos inj ss witness.2.1,
    A.reads u h witness,max_eq_right large.le]

end
end Ericksen.Plane.CylinderModes
