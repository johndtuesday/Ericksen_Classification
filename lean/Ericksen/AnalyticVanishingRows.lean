import Ericksen.CylinderIdealTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentials of scalar analytic functions vanishing on the given set near
the mark. Taking sums or scalar multiples preserves the vanishing germ. -/
def vanishingRows (S : Set E) (o : E) : Submodule ℝ (Module.Dual ℝ E) where
  carrier := {l | ∃ f : E → ℝ, AnalyticAt ℝ f o ∧ (∀ᶠ x in 𝓝[S] o,f x=0) ∧ (fderiv ℝ f o).toLinearMap=l}
  zero_mem' := ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ => rfl,by simp⟩
  add_mem' := by
    rintro l m ⟨f,af,zf,rfl⟩ ⟨g,ag,zg,rfl⟩
    refine ⟨fun x => f x+g x,af.add ag,(zf.and zg).mono (fun x hz => by simp [hz.1,hz.2]),?_⟩
    rw [(af.differentiableAt.hasFDerivAt.add ag.differentiableAt.hasFDerivAt).fderiv]; rfl
  smul_mem' := by
    rintro c l ⟨f,af,zf,rfl⟩
    refine ⟨fun x => c*f x,analyticAt_const.mul af,zf.mono (fun x hz => by simp [hz]),?_⟩
    rw [(af.differentiableAt.hasFDerivAt.const_mul c).fderiv]; rfl

/-- The analytic ideal tangent is the common kernel of the vanishing rows. -/
theorem vanishing_rows_coannihilator (S : Set E) (o : E) :
    (vanishingRows S o).dualCoannihilator=idealTangent S o := by
  ext v
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h f af z; exact h _ ⟨f,af,z,rfl⟩
  · rintro h l ⟨f,af,z,rfl⟩; exact h f af z

/-- In finite dimension each individual covector annihilating the ideal tangent
is the differential of one actual analytic vanishing germ. -/
theorem ideal_tangent_annihilator [FiniteDimensional ℝ E] (S : Set E) (o : E) :
    (idealTangent S o).dualAnnihilator=vanishingRows S o := by
  rw [←vanishing_rows_coannihilator]; exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-- All components of a finite-dimensional linear normal map can be realized
simultaneously by one analytic vector function vanishing on nearby actual states. -/
theorem realize_normal_differential {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) (o : ι → ℝ)
    (N : (ι → ℝ) →L[ℝ] (ι → ℝ)) (normal : ∀ v∈idealTangent S o,N v=0) :
    ∃ g : (ι → ℝ) → (ι → ℝ), AnalyticAt ℝ g o ∧ (∀ᶠ x in 𝓝[S] o,g x=0) ∧ HasFDerivAt g N o := by
  classical
  let row (i : ι) := (ContinuousLinearMap.proj i).comp N
  have regs (i : ι) : (row i).toLinearMap∈vanishingRows S o := by
    rw [←ideal_tangent_annihilator,Submodule.mem_dualAnnihilator]
    intro v hv; change N v i=0; rw [normal v hv]; rfl
  choose f af zero deriv using regs
  refine ⟨fun x i => f i x,AnalyticAt.pi af,?_,?_⟩
  · filter_upwards [eventually_all.mpr zero] with x h; exact funext h
  · apply hasFDerivAt_pi'.mpr; intro i
    have eq : fderiv ℝ (f i) o=row i := ContinuousLinearMap.ext (fun v => LinearMap.congr_fun (deriv i) v)
    simpa only [eq] using (af i).differentiableAt.hasFDerivAt

end
end Ericksen.Plane.CylinderModes
