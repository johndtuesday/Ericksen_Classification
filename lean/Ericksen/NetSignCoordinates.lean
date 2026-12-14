import Ericksen.PhysicalTransversePole
import Ericksen.OrderedFrameSigns
import Mathlib.Analysis.Calculus.FDeriv.Equiv
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open Ericksen.Plane.ScrewExterior
noncomputable section

/-- Multiplier associated to a principal coordinate reversal. -/
def netSign (s : Fin 3 → Bool) (k : Fin 3) : ℝ := if s k then -1 else 1

/-- Each principal sign is its own inverse. -/
theorem net_sign_unit (s : Fin 3 → Bool) (k : Fin 3) : netSign s k*netSign s k=1 := by
  cases h : s k <;> norm_num [netSign,h]

/-- Simultaneous relabeling of three Cartesian coordinates as a linear
equivalence. Independent sign choices of either parity are allowed. -/
def netSignEquiv (s : Fin 3 → Bool) : V ≃L[ℝ] V :=
  (show V ≃ₗ[ℝ] V from {
    toFun:=fun x k=>netSign s k*x k
    invFun:=fun x k=>netSign s k*x k
    left_inv:=fun x=>by funext k;change netSign s k*(netSign s k*x k)=x k;rw [←mul_assoc,net_sign_unit,one_mul]
    right_inv:=fun x=>by funext k;change netSign s k*(netSign s k*x k)=x k;rw [←mul_assoc,net_sign_unit,one_mul]
    map_add':=fun x y=>by funext k;exact mul_add _ _ _
    map_smul':=fun c x=>by funext k;change netSign s k*(c*x k)=c*(netSign s k*x k);ring
  }).toContinuousLinearEquiv

/-- Applying the same relabeling twice restores the original coordinates. -/
theorem net_sign_invol (s : Fin 3 → Bool) (x : V) : netSignEquiv s (netSignEquiv s x)=x :=
  (netSignEquiv s).left_inv x

/-- Coordinate basis vector under a signed relabeling. -/
theorem net_sign_axis (s : Fin 3 → Bool) (i : Fin 3) : netSignEquiv s (basisVector i)=netSign s i • basisVector i := by
  funext j
  change netSign s j*basisVector i j=netSign s i*basisVector i j
  by_cases h : j=i <;> simp [basisVector,h]

/-- Two corresponding points have corresponding full neighborhood filters. -/
theorem net_sign_tendsto (s : Fin 3 → Bool) (x : V) : Tendsto (netSignEquiv s) (𝓝 (netSignEquiv s x)) (𝓝 x) := by
  simpa only [net_sign_invol] using (netSignEquiv s).continuous.continuousAt (x:=netSignEquiv s x) |>.tendsto

/-- Chain rule for a scalar pullback, valid for the total Fréchet
derivative on either side of the sign change. -/
theorem net_sign_partial (s : Fin 3 → Bool) (u : V → ℝ) (x : V) (i : Fin 3) :
    pd i (u ∘ netSignEquiv s) x=netSign s i*pd i u (netSignEquiv s x) := by
  unfold pd;rw [(netSignEquiv s).comp_right_fderiv]
  change fderiv ℝ u _ (netSignEquiv s (basisVector i))=_
  rw [net_sign_axis,map_smul];rfl

/-- Conjugating a vector field by the relabeling transports its actual
derivative, including the point and the vector on which it is evaluated. -/
theorem net_sign_derivative (s : Fin 3 → Bool) (X : V → V) (x v : V) :
    fderiv ℝ (netSignEquiv s ∘ X ∘ netSignEquiv s) x v=
      netSignEquiv s (fderiv ℝ X (netSignEquiv s x) (netSignEquiv s v)) := by
  rw [(netSignEquiv s).comp_fderiv,(netSignEquiv s).comp_right_fderiv];rfl

/-- The component of an orthogonal conjugation picks up the two axis signs. -/
theorem net_sign_conjugate_entry (s : Fin 3 → Bool) (M : Mat) (i j : Fin 3) :
    BlockStress.conjugate (signMatrix s) M i j=netSign s i*M i j*netSign s j := by
  simp [BlockStress.conjugate,signMatrix,netSign,diagonal_mul,mul_diagonal]

/-- The Jacobian matrix of a simultaneously relabeled map is the
orthogonal conjugate of its original Jacobian. -/
theorem net_sign_gradient (s : Fin 3 → Bool) (X : Material → Current) (x : V) :
    gradient (fun m=>⟨netSignEquiv s ((X ⟨netSignEquiv s m.coords⟩).coords)⟩) x=
      BlockStress.conjugate (signMatrix s) (gradient X (netSignEquiv s x)) := by
  ext i j
  rw [net_sign_conjugate_entry]
  let Z:=fun y : V=>(X ⟨y⟩).coords
  change fderiv ℝ (netSignEquiv s ∘ Z ∘ netSignEquiv s) x (basisVector j) i=_
  rw [net_sign_derivative,net_sign_axis,map_smul]
  change netSign s i*(netSign s j*(fderiv ℝ Z (netSignEquiv s x) (basisVector j)) i)=(netSign s i*(fderiv ℝ Z (netSignEquiv s x) (basisVector j)) i)*netSign s j
  ring
end
end Ericksen.OneTwist
