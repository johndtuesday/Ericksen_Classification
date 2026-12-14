import Ericksen.MarkedAmplitude

namespace Ericksen.Phase
noncomputable section
open Set Filter Topology Metric Matrix Local Frame KillingFlow

/-- Restoring the original spatial scale sends the finite zoom generator at
every displacement to the original generator at the restored point. -/
theorem restored_generator (s : OrbitSection) (x : V) :
    s.zoomGenerator.field x=s.generator.field (undilate s.origin s.scale x) := by
  simp [OrbitSection.zoomGenerator,Generator.field,undilate,map_add,map_smul]
  abel

private theorem restore_deriv (o : V) (δ : ℝ) (x : V) :
    HasFDerivAt (undilate o δ) (δ • ContinuousLinearMap.id ℝ V) x :=
  ((hasFDerivAt_id x).const_smul δ).const_add o

/-- Original physical section agreement and generator intertwining imply
agreement with the actual map on a full restored flow-chart germ. The two
rulers have the same nonzero zoom scale. -/
theorem restored_flow_agreement (t s : OrbitSection) (F : V → V) (p : P) (scale : t.scale=s.scale)
    (nz : t.scale≠0) (reg : ContinuousAt t.position p)
    (section_eq : ∀ᶠ x in 𝓝 p,F (physicalPoint t x)=physicalPoint s x)
    (push : ∀ᶠ y in 𝓝 (physicalPoint t p),DifferentiableAt ℝ F y ∧
      fderiv ℝ F y (t.generator.field y)=s.generator.field (F y)) :
    (fun z => F (undilate t.origin t.scale (t.flowChart z))) =ᶠ[𝓝 (sliceMap p)]
      fun z => undilate s.origin s.scale (s.flowChart z) := by
  let f x:=t.scale⁻¹ • (F (undilate t.origin t.scale x)-s.origin)
  have restore (x) : undilate s.origin s.scale (f x)=F (undilate t.origin t.scale x):=by
    simp [undilate,f,←scale,smul_smul,mul_inv_cancel₀ nz]
  have de {x} (df : DifferentiableAt ℝ F (undilate t.origin t.scale x)) :
      HasFDerivAt f (fderiv ℝ F (undilate t.origin t.scale x)) x:=by
    have h:=(((df.hasFDerivAt.comp x (restore_deriv _ _ _)).sub_const s.origin).const_smul t.scale⁻¹)
    convert h using 1
    ext u i
    simp [ContinuousLinearMap.comp_apply,smul_smul,inv_mul_cancel₀ nz]
  have sec : f ∘ t.position =ᶠ[𝓝 p] s.position:=by
    filter_upwards [section_eq] with x hx
    change t.scale⁻¹ • (F (physicalPoint t x)-s.origin)=_
    rw [hx]; simp [physicalPoint,undilate,←scale,smul_smul,inv_mul_cancel₀ nz]
  have near:=(restore_deriv t.origin t.scale (t.position p)).continuousAt.tendsto.eventually push
  have germ:=match_flow_charts t s f reg sec (near.mono fun x hx => by
    have d:=de hx.1
    exact ⟨d.differentiableAt,by rw [d.fderiv,restored_generator,restored_generator,restore]; exact hx.2⟩)
  exact germ.mono fun z hz => (restore (t.flowChart z)).symm.trans (congrArg (undilate s.origin s.scale) hz)

/-- Differentiating actual restored flow-chart agreement cancels the common
nonzero dilation. The Cartesian derivative is taken at the physical target
point and sends each normalized target column to its material counterpart. -/
theorem restored_flow_derivative (t s : OrbitSection) (F : V → V) (z : V)
    (scale : t.scale=s.scale) (nz : t.scale≠0)
    (dt : DifferentiableAt ℝ t.flowChart z) (ds : DifferentiableAt ℝ s.flowChart z)
    (df : DifferentiableAt ℝ F (undilate t.origin t.scale (t.flowChart z)))
    (agree : (fun z => F (undilate t.origin t.scale (t.flowChart z))) =ᶠ[𝓝 z]
      fun z => undilate s.origin s.scale (s.flowChart z)) (w : V) :
    fderiv ℝ F (undilate t.origin t.scale (t.flowChart z)) (fderiv ℝ t.flowChart z w)=
      fderiv ℝ s.flowChart z w := by
  have l:=df.hasFDerivAt.comp z ((restore_deriv t.origin t.scale _).comp z dt.hasFDerivAt)
  have r:=(restore_deriv s.origin s.scale _).comp z ds.hasFDerivAt
  have h:=DFunLike.congr_fun (l.unique (r.congr_of_eventuallyEq agree)) w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    map_smul,←scale] at h
  exact (smul_right_injective _ nz) h

end
end Ericksen.Phase
