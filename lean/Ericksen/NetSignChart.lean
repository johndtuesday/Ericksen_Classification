import Ericksen.NetSignCoordinates
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open Ericksen.Plane.ScrewExterior Ericksen.Phase
noncomputable section

/-- The sign matrix is orthogonal for both determinant signs. -/
theorem net_sign_orthogonal (s : Fin 3 → Bool) : (signMatrix s).transpose*signMatrix s=1 := by
  rw [show (signMatrix s).transpose=signMatrix s from diagonal_transpose _,signMatrix_square]

/-- A simultaneous sign change preserves the determinant, including for
an odd number of reversed axes. -/
theorem net_sign_conjugate_det (s : Fin 3 → Bool) (M : Mat) :
    (BlockStress.conjugate (signMatrix s) M).det=M.det := by
  simp only [BlockStress.conjugate,det_mul,det_transpose]
  linear_combination M.det*BlockStress.det_square _ (net_sign_orthogonal s)

/-- Orthogonal sign conjugation commutes with taking a matrix product. -/
theorem net_sign_conjugate_mul (s : Fin 3 → Bool) (A B : Mat) :
    BlockStress.conjugate (signMatrix s) (A*B)=BlockStress.conjugate (signMatrix s) A*BlockStress.conjugate (signMatrix s) B := by
  unfold BlockStress.conjugate
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc (signMatrix s).transpose (signMatrix s),net_sign_orthogonal,one_mul]

/-- Orthogonal sign conjugation commutes with transposition. -/
theorem net_sign_conjugate_transpose (s : Fin 3 → Bool) (M : Mat) :
    (BlockStress.conjugate (signMatrix s) M).transpose=BlockStress.conjugate (signMatrix s) M.transpose := by
  simp [BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]

/-- Diagonal weights are fixed by the signed coordinate transformation. -/
theorem net_sign_conjugate_diagonal (s : Fin 3 → Bool) (d : V) :
    BlockStress.conjugate (signMatrix s) (diagonal d)=diagonal d := by
  ext i j;rw [net_sign_conjugate_entry]
  by_cases eq : i=j
  · subst j;simp only [diagonal_apply_eq];linear_combination d i*net_sign_unit s i
  · simp [diagonal_apply_ne _ eq]

/-- A placement with the same Cartesian reflection on its domain and
range is an oriented chart, with reflected domains and inverse placement. -/
def netSignChart (s : Fin 3 → Bool) (c : Chart) : Chart where
  source := netSignEquiv s ⁻¹' c.source
  target := netSignEquiv s ⁻¹' c.target
  openSource := c.openSource.preimage (netSignEquiv s).continuous
  openTarget := c.openTarget.preimage (netSignEquiv s).continuous
  base := ⟨netSignEquiv s c.base.coords⟩
  hasBase := by change netSignEquiv s (netSignEquiv s c.base.coords)∈c.source;rw [net_sign_invol];exact c.hasBase
  place := fun x=>⟨netSignEquiv s (placed c (netSignEquiv s x.coords))⟩
  inverse := fun y=>⟨netSignEquiv s (inverseCoord c (netSignEquiv s y.coords))⟩
  mapsTo := by intro x hx;change netSignEquiv s (netSignEquiv s (placed c (netSignEquiv s x)))∈c.target;rw [net_sign_invol];exact c.mapsTo _ hx
  inverseMapsTo := by intro y hy;change netSignEquiv s (netSignEquiv s (inverseCoord c (netSignEquiv s y)))∈c.source;rw [net_sign_invol];exact c.inverseMapsTo _ hy
  leftInv := by
    intro x hx;apply congrArg Material.mk
    change netSignEquiv s (inverseCoord c (netSignEquiv s (netSignEquiv s (placed c (netSignEquiv s x)))))=x
    rw [net_sign_invol,show inverseCoord c (placed c (netSignEquiv s x))=netSignEquiv s x from congrArg Material.coords (c.leftInv _ hx),net_sign_invol]
  rightInv := by
    intro x hx;apply congrArg Current.mk
    change netSignEquiv s (placed c (netSignEquiv s (netSignEquiv s (inverseCoord c (netSignEquiv s x)))))=x
    rw [net_sign_invol,show placed c (inverseCoord c (netSignEquiv s x))=netSignEquiv s x from congrArg Current.coords (c.rightInv _ hx),net_sign_invol]
  smooth := (netSignEquiv s).contDiff.comp_contDiffOn (c.smooth.comp (netSignEquiv s).contDiff.contDiffOn (fun _ hx=>hx))
  smoothInverse := (netSignEquiv s).contDiff.comp_contDiffOn (c.smoothInverse.comp (netSignEquiv s).contDiff.contDiffOn (fun _ hx=>hx))
  oriented := by intro x hx;rw [show gradient (fun m=>⟨netSignEquiv s (placed c (netSignEquiv s m.coords))⟩) x=_ from net_sign_gradient s c.place x,net_sign_conjugate_det];exact c.oriented _ hx

/-- The image of the new material mark is the reflected old spatial mark. -/
theorem net_sign_chart_mark (s : Fin 3 → Bool) (c : Chart) :
    placed (netSignChart s c) (netSignChart s c).base.coords=netSignEquiv s (placed c c.base.coords) := by
  change netSignEquiv s (placed c (netSignEquiv s (netSignEquiv s _)))=_
  rw [net_sign_invol]

/-- The spatial left Cauchy–Green tensor transforms by the same sign
conjugation at the corresponding spatial point. -/
theorem net_sign_spatial_tensor (s : Fin 3 → Bool) (c : Chart) (y : V) :
    spatialB (netSignChart s c) y=BlockStress.conjugate (signMatrix s) (spatialB c (netSignEquiv s y)) := by
  unfold spatialB
  rw [show ∀ x,gradient (netSignChart s c).place x=_ from net_sign_gradient s c.place]
  have inv : netSignEquiv s ((netSignChart s c).inverse ⟨y⟩).coords=inverseCoord c (netSignEquiv s y):=net_sign_invol _ _
  rw [inv,net_sign_conjugate_mul];dsimp only;rw [net_sign_conjugate_transpose];rfl
end
end Ericksen.OneTwist
