import Ericksen.PrincipalSurfaceCylinder

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix
variable {U : Set P} {X : P→V} {e : Fin 3→P→V} {h : Fin 2→P→ℝ} {k : Fin 2→ℝ}

/-- In any constant-curvature principal net with equal eigenvalues, the scalar
Weingarten equation holds on every tangent vector and the unit normal
annihilates the full surface differential. -/
theorem principal_net_umbilic_data (a : ConstantPrincipalNet U X e h k) {z : P} (hz : z∈U)
    (eq : k 0=k 1) : fderiv ℝ (e 2) z=(-k 0) • fderiv ℝ X z ∧
      dot (e 2 z) (e 2 z)=1 ∧ ∀ v,dot (e 2 z) (fderiv ℝ X z v)=0 := by
  have dec (v : P) : v=v 0 • basisVector 0+v 1 • basisVector 1:=by
    ext i;fin_cases i <;> simp [basisVector]
  have h0:=a.shape 0 z hz
  have h1:=a.shape 1 z hz
  rw [←eq] at h1
  refine ⟨?_,by simpa using a.unit z hz 2 2,?_⟩
  · ext v j;have read : fderiv ℝ (e 2) z v=(-k 0) • fderiv ℝ X z v:=by
      conv_lhs => arg 2;rw [dec v]
      conv_rhs => arg 2;arg 2;rw [dec v]
      simp only [map_add,map_smul]
      change v 0 • surfacePartial 0 (e 2) z+v 1 • surfacePartial 1 (e 2) z=
        (-k 0) • (v 0 • surfacePartial 0 X z+v 1 • surfacePartial 1 X z)
      rw [h0,h1,smul_add,smul_comm (v 0),smul_comm (v 1)]
    exact congrFun read j
  · intro v
    have o (i : Fin 2) : dotProduct (e 2 z) (surfacePartial i X z)=0:=by
      have ne : (2:Fin 3)≠i.castSucc:=by fin_cases i <;> decide
      have gram:=a.unit z hz 2 i.castSucc
      rw [a.tangent i z hz,dotProduct_smul,show dotProduct (e 2 z) (e i.castSucc z)=0 by simpa only [if_neg ne] using gram,smul_zero]
    rw [dec v,map_add,map_smul,map_smul];change dotProduct _ (_+_)=0
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    change v 0 • dotProduct (e 2 z) (surfacePartial 0 X z)+v 1 • dotProduct (e 2 z) (surfacePartial 1 X z)=0
    rw [o,o,smul_zero,smul_zero,add_zero]

/-- On an arbitrary connected constant principal net the equal-curvature case
gives parallel planes or concentric spheres for the whole signed offset family.
The rates and the tangent plane come from the surface data. -/
theorem principal_net_umbilic_layers (a : ConstantPrincipalNet U X e h k) (op : IsOpen U)
    (conn : IsPreconnected U) (eq : k 0=k 1) {w : P} (hw : w∈U) :
    (k 0=0 → ∀ z∈U,e 2 z=e 2 w ∧ ∀ ρ : ℝ,dot (e 2 w) (X z+ρ • e 2 z)=dot (e 2 w) (X w)+ρ) ∧
    (k 0≠0 → ∃ C : V,∀ z∈U,∀ ρ : ℝ,X z+ρ • e 2 z=C+(ρ-(k 0)⁻¹) • e 2 z ∧
      dot (X z+ρ • e 2 z-C) (X z+ρ • e 2 z-C)=(ρ-(k 0)⁻¹)^2) := by
  exact umbilic_parallel_layers op conn (fun z hz=>⟨(a.position z hz).differentiableAt (by decide),
    (a.frame 2 z hz).differentiableAt (by decide),(principal_net_umbilic_data a hz eq).1⟩)
    (fun z hz=>(principal_net_umbilic_data a hz eq).2) hw

/-- Distinct constant principal curvatures on a regular connected principal
net give one fixed circular-cylinder axis and exactly one nonzero curvature,
with the flat direction selected by the proof from the two original labels. -/
theorem distinct_principal_net_is_cylindrical (a : ConstantPrincipalNet U X e h k) (op : IsOpen U)
    (conn : IsPreconnected U) (diff : k 0≠k 1) {w : P} (hw : w∈U) :
    ∃ i j : Fin 2,k i≠0 ∧ k j=0 ∧ ∃ C T : V,dot T T=1 ∧ ∀ z∈U,∃ s : ℝ,dot T (e 2 z)=0 ∧
      ∀ ρ : ℝ,X z+ρ • e 2 z=C+s • T+(ρ-(k i)⁻¹) • e 2 z ∧
        dot (X z+ρ • e 2 z-(C+s • T)) (X z+ρ • e 2 z-(C+s • T))=(ρ-(k i)⁻¹)^2 := by
  rcases mul_eq_zero.mp (principal_net_gauss_zero a op hw diff) with zero|zero
  · have nz : k 1≠0:=fun q=>diff (zero.trans q.symm)
    exact ⟨1,0,nz,zero,principal_net_cylinder a op conn diff nz zero hw⟩
  · have nz : k 0≠0:=fun q=>diff (q.trans zero.symm)
    exact ⟨0,1,nz,zero,principal_net_cylinder a op conn diff nz zero hw⟩

end
end Ericksen.Variable
