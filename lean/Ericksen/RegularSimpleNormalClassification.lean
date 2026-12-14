import Ericksen.SimpleNormalOrbitClassification
import Ericksen.MixedOrbitFamilyReturn
import Ericksen.RegularPlaneFamilyReturn
import Ericksen.RepeatedNormalExclusion
import Ericksen.Sufficiency

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The homogeneous family and the four Euclidean orbit correspondences of
Proposition B.5, with the project's original parameter constraints. -/
def regularVariableFamily : Family→Prop
  | .logCylinder .. => False
  | _ => True

/-- Every common marked planar or cylindrical development is a listed
affine, plane-to-cylinder, cylinder-to-plane, or cylinder-to-cylinder family. -/
theorem based_models_listed {c : Chart} (iso : isochoric c) (models : basedOrbitModels c) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f := by
  obtain ⟨F,G,mat,cur,base,_,eq⟩:=models
  rcases mat with ⟨o,A,B,ind,rfl⟩ | ⟨g,r,k,d,a,b,proper,pr,live,rfl⟩
  · rcases cur with ⟨p,U,W,j,rfl⟩ | ⟨g,r,k,d,a,b,_,pr,live,rfl⟩
    · obtain ⟨M,v,det,h⟩:=planar_models_listed iso ind j base eq
      refine ⟨_,?_,h⟩;exact trivial
    · obtain ⟨α,β,γ,e,nz,h⟩:=plane_round_listed pr live ind base eq
      refine ⟨_,?_,h⟩;exact trivial
  · rcases cur with ⟨o,A,B,ind,rfl⟩ | ⟨h,t,K,D,A,B,_,pt,nt,rfl⟩
    · obtain ⟨α,β,γ,nz,h⟩:=round_plane_listed proper pr live ind base eq
      refine ⟨_,?_,h⟩;exact trivial
    · obtain ⟨s,C,k',d',a',b',det,h⟩:=round_round_listed proper pr pt live nt base eq
      refine ⟨_,?_,h⟩;exact trivial

/-- Proposition B.5 on the original marked chart. An isochoric placement
with the B.2 spectral balances, the measured B.3 inverse ruler, and fixed local
multiplicity agrees with the homogeneous family or one of Families 1 through 4. -/
theorem physical_simple_normal_listed {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ}
    {P : Fin 3→V→Mat} {p q : ℝ→ℝ} (iso : isochoric c)
    (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords))
    (phy : spectralInverseRuler c u d P (placed c c.base.coords))
    (mult : (∀ᶠ y in 𝓝 (placed c c.base.coords),Function.Injective (fun i=>d i (u y))) ∨
      (∀ᶠ y in 𝓝 (placed c c.base.coords),d 1 (u y)=d 2 (u y))) :
    ∃ f : Family,regularVariableFamily f ∧ listedFamily c f := by
  rcases simple_normal_physical_orbit_models iso patch phy mult with ⟨Q,K,orth,H⟩ | models
  · refine ⟨_,?_,H⟩;exact trivial
  · exact based_models_listed iso models

/-- The two regular spectral inputs for the variable-invariant classification,
with their fields quantified on the marked physical germ. -/
def regularVariableSpectralPatch (c : Chart) : Prop :=
  (∃ (u : V→ℝ) (d : Fin 3→ℝ→ℝ) (P : Fin 3→V→Mat) (p q : ℝ→ℝ),
    simpleNormalSpectralBalance u d P p q (placed c c.base.coords) ∧ spectralInverseRuler c u d P (placed c c.base.coords) ∧
    ((∀ᶠ y in 𝓝 (placed c c.base.coords),Function.Injective (fun i=>d i (u y))) ∨
      (∀ᶠ y in 𝓝 (placed c c.base.coords),d 1 (u y)=d 2 (u y)))) ∨
  ∃ (u : V→ℝ) (m : V→V) (p : ℝ→ℝ),repeatedDirectorPatch c u m p (placed c c.base.coords)

/-- On a regular physical patch, combine the complete four orbit
correspondences with the B.16 exclusion and the six-family sufficiency theorem.
This conclusion requires the explicit physical spectral patch as input. -/
theorem regular_variable_physical_return {c : Chart} (iso : isochoric c) (data : regularVariableSpectralPatch c) :
    (∃ f : Family,regularVariableFamily f ∧ listedFamily c f) ∧ incompressible c := by
  have listed' : ∃ f : Family,regularVariableFamily f ∧ listedFamily c f:=by
    rcases data with ⟨u,d,P,p,q,patch,phy,mult⟩ | ⟨u,m,p,patch⟩
    · exact physical_simple_normal_listed iso patch phy mult
    · exact (physical_repeated_normal_exclusion patch).elim
  refine ⟨listed',?_⟩
  obtain ⟨f,_,h⟩:=listed'
  exact sufficiency_proved c ((listed_iff_exists_family c).2 ⟨f,h⟩)
end
end Ericksen.Variable
