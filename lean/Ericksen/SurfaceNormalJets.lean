import Ericksen.PrincipalSurfaceCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A unit normal has a tangent derivative in every parameter direction.
Only unit length on a neighborhood and differentiability at the mark enter. -/
theorem surface_unit_normal_rate {N : P→V} {z : P} (sn : DifferentiableAt ℝ N z)
    (unit : ∀ᶠ y in 𝓝 z,dot (N y) (N y)=1) (t : P) :
    dot (fderiv ℝ N z t) (N z)=0 := by
  have eq : (fun y=>dot (N y) (N y)) =ᶠ[𝓝 z] fun _=>1 := unit
  have atbasis (i : Fin 2) : dot (surfacePartial i N z) (N z)=0 := by
    have d:=surface_partial_dot sn sn i
    rw [show surfacePartial i (fun y=>dot (N y) (N y)) z=0 by
       change fderiv ℝ _ z (basisVector i)=0;rw [eq.fderiv_eq,fderiv_const];rfl] at d
    have comm : dot (N z) (surfacePartial i N z)=dot (surfacePartial i N z) (N z):=dotProduct_comm ..
    linarith
  have decomp : t=t 0 • basisVector 0+t 1 • basisVector 1 := by ext i;fin_cases i <;> simp [basisVector]
  rw [decomp,map_add,map_smul,map_smul]
  change dotProduct (_+_) _=_
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,show dotProduct (fderiv ℝ N z (basisVector 0)) (N z)=0 from atbasis 0,
    show dotProduct (fderiv ℝ N z (basisVector 1)) (N z)=0 from atbasis 1,smul_zero,smul_zero,add_zero]

/-- In coordinates the signed normal derivative equals the measured
normal component of the position Hessian. This differentiates the
orthogonality identity of the actual immersion. -/
theorem surface_normal_hessian {X N : P→V} {z : P} (sx : ContDiffAt ℝ 2 X z)
    (sn : DifferentiableAt ℝ N z) (orth : ∀ᶠ y in 𝓝 z,∀ v,dot (N y) (fderiv ℝ X y v)=0)
    (i j : Fin 2) :
    -dot (surfacePartial i N z) (surfacePartial j X z)=
      dot (N z) (surfacePartial i (surfacePartial j X) z) := by
  have tj : DifferentiableAt ℝ (surfacePartial j X) z :=
    ((sx.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply (differentiableAt_const _)
  have eq : (fun y=>dot (N y) (surfacePartial j X y)) =ᶠ[𝓝 z] fun _=>0 := orth.mono fun _ h=>h _
  have d:=surface_partial_dot sn tj i
  rw [show surfacePartial i (fun y=>dot (N y) (surfacePartial j X y)) z=0 by
     change fderiv ℝ _ z (basisVector i)=0;rw [eq.fderiv_eq,fderiv_const];rfl] at d
  linarith

/-- Symmetry of the measured second fundamental form follows from mixed
Cartesian derivatives of the position at the mark. -/
theorem surface_normal_form_symmetric {X N : P→V} {z : P} (sx : ContDiffAt ℝ 2 X z)
    (sn : DifferentiableAt ℝ N z) (orth : ∀ᶠ y in 𝓝 z,∀ v,dot (N y) (fderiv ℝ X y v)=0)
    (i j : Fin 2) :
    -dot (surfacePartial i N z) (surfacePartial j X z)=
      -dot (surfacePartial j N z) (surfacePartial i X z) := by
  rw [surface_normal_hessian sx sn orth,surface_normal_hessian sx sn orth,surface_partial_commute sx i j]

end
end Ericksen.Variable
