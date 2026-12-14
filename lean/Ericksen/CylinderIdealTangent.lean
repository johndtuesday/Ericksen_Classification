import Ericksen.CylinderPhysicalVariations
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Common kernel of the differentials of scalar analytic germs vanishing on the
nearby actual states S. S has no smoothness or local parametrization hypothesis. -/
def idealTangent (S : Set E) (P : E) : Submodule ℝ E where
  carrier := {v | ∀ f : E → ℝ, AnalyticAt ℝ f P → (∀ᶠ x in 𝓝[S] P, f x=0) → fderiv ℝ f P v=0}
  zero_mem' := by intro f _ _; exact map_zero _
  add_mem' := by intro u v hu hv f hf hz; rw [map_add,hu f hf hz,hv f hf hz,add_zero]
  smul_mem' := by intro a u hu f hf hz; rw [map_smul,hu f hf hz,smul_zero]

/-- Scalar analytic germs agreeing on nearby actual states have the same
differential along each vector in the ideal tangent. -/
theorem scalar_tangent_identity {S : Set E} {P v : E} (hv : v∈idealTangent S P)
    {f g : E → ℝ} (af : AnalyticAt ℝ f P) (ag : AnalyticAt ℝ g P)
    (eq : f =ᶠ[𝓝[S] P] g) : fderiv ℝ f P v=fderiv ℝ g P v := by
  have zero := hv (f-g) (af.sub ag) (eq.mono (fun x hx => sub_eq_zero.mpr hx))
  change fderiv ℝ (fun x => f x - g x) P v=0 at zero
  rw [fderiv_sub af.differentiableAt ag.differentiableAt] at zero
  exact sub_eq_zero.mp zero

/-- The ideal tangent also differentiates vector-valued analytic identities.
Continuous scalar functionals separate a putative nonzero difference. -/
theorem tangent_identity {S : Set E} {P v : E} (hv : v∈idealTangent S P)
    {f g : E → F} (af : AnalyticAt ℝ f P) (ag : AnalyticAt ℝ g P)
    (eq : f =ᶠ[𝓝[S] P] g) : fderiv ℝ f P v=fderiv ℝ g P v := by
  by_contra bad
  obtain ⟨ℓ,_,detect⟩ := exists_dual_vector ℝ _ (sub_ne_zero.mpr bad)
  have same := scalar_tangent_identity hv ((ℓ.analyticAt (f P)).comp af) ((ℓ.analyticAt (g P)).comp ag)
    (eq.fun_comp ℓ)
  rw [fderiv_comp _ ℓ.differentiableAt af.differentiableAt,
      fderiv_comp _ ℓ.differentiableAt ag.differentiableAt,ℓ.fderiv,ℓ.fderiv] at same
  change ℓ (fderiv ℝ f P v)=ℓ (fderiv ℝ g P v) at same
  rw [map_sub,same,sub_self] at detect
  exact bad (sub_eq_zero.mp (norm_eq_zero.mp detect.symm))

/-- Analytic maps taking nearby actual states to nearby actual states carry the
ideal tangent to the target ideal tangent. The map need only act locally on S. -/
theorem map_ideal_tangent {S : Set E} {U : Set F} {P v : E} (hv : v∈idealTangent S P)
    (f : E → F) (af : AnalyticAt ℝ f P) (maps : Tendsto f (𝓝[S] P) (𝓝[U] (f P))) :
    fderiv ℝ f P v∈idealTangent U (f P) := by
  intro g ag zero
  have dp := hv (g ∘ f) (ag.comp af) (maps.eventually zero)
  rw [fderiv_comp _ ag.differentiableAt af.differentiableAt] at dp
  exact dp

/-- Analytic jet recovery which inverts reconstruction only on actual states
already gives a left inverse on the entire ideal tangent. -/
theorem recovery_differential {S : Set E} {P v : E} (hv : v∈idealTangent S P)
    (read : E → F) (recover : F → E) (ar : AnalyticAt ℝ read P)
    (aj : AnalyticAt ℝ recover (read P)) (identity : recover ∘ read =ᶠ[𝓝[S] P] id) :
    fderiv ℝ recover (read P) (fderiv ℝ read P v)=v := by
  have h := tangent_identity hv (aj.comp ar) analyticAt_id identity
  simpa [fderiv_comp _ aj.differentiableAt ar.differentiableAt] using h

/-- Reconstruction has injective differential on the ideal tangent when it admits
analytic recovery on actual states. This conclusion includes nonintegrable directions. -/
theorem reconstruction_injective {S : Set E} {P : E} (read : E → F) (recover : F → E)
    (ar : AnalyticAt ℝ read P) (aj : AnalyticAt ℝ recover (read P))
    (identity : recover ∘ read =ᶠ[𝓝[S] P] id) :
    Set.InjOn (fderiv ℝ read P) (idealTangent S P : Set E) := by
  intro u hu v hv same
  calc
    u = _ := (recovery_differential hu read recover ar aj identity).symm
    _ = _ := congrArg (fderiv ℝ recover (read P)) same
    _ = v := recovery_differential hv read recover ar aj identity

/-- Radial equivariance on actual states differentiates on every ideal tangent
vector. The source and target dynamics are evaluated at the specified base states. -/
theorem reconstruction_equivariant {S : Set E} {P v : E} (hv : v∈idealTangent S P)
    (read : E → F) (flow : E → E) (scale : F → F)
    (ar : AnalyticAt ℝ read P) (arf : AnalyticAt ℝ read (flow P))
    (af : AnalyticAt ℝ flow P) (as : AnalyticAt ℝ scale (read P))
    (eq : read ∘ flow =ᶠ[𝓝[S] P] scale ∘ read) :
    fderiv ℝ read (flow P) (fderiv ℝ flow P v)=
      fderiv ℝ scale (read P) (fderiv ℝ read P v) := by
  have h := tangent_identity hv (arf.comp af) (as.comp ar) eq
  simpa [fderiv_comp _ arf.differentiableAt af.differentiableAt,
    fderiv_comp _ as.differentiableAt ar.differentiableAt] using h

end
end Ericksen.Plane.CylinderModes
