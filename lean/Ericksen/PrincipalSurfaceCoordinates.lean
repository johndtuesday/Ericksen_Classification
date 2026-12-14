import Ericksen.UmbilicLayerSurfaces
import Ericksen.RulingShapeAlgebra
import Ericksen.OrbitQuotientCalculus

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector or scalar coordinate derivative on a two-dimensional surface
parameter domain, evaluated on the indicated Cartesian parameter vector. -/
def surfacePartial (i : Fin 2) (f : P→E) (z : P) : E:=fderiv ℝ f z (basisVector i)

/-- Coordinate mixed derivatives of any C² scalar or vector surface reading commute. -/
theorem surface_partial_commute {f : P→E} {z : P} (s : ContDiffAt ℝ 2 f z) (i j : Fin 2) :
    surfacePartial i (surfacePartial j f) z=surfacePartial j (surfacePartial i f) z := by
  have reg:=(s.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have read (a b : Fin 2) : surfacePartial a (surfacePartial b f) z=
      fderiv ℝ (fderiv ℝ f) z (basisVector a) (basisVector b):=by
    unfold surfacePartial;rw [fderiv_clm_apply reg (differentiableAt_const _)];simp
  rw [read,read];exact s.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Differentiate a scaled tangent vector in either parameter direction. -/
theorem surface_partial_smul {f : P→ℝ} {v : P→E} {z : P} (df : DifferentiableAt ℝ f z)
    (dv : DifferentiableAt ℝ v z) (i : Fin 2) :
    surfacePartial i (fun t=>f t • v t) z=surfacePartial i f z • v z+f z • surfacePartial i v z := by
  unfold surfacePartial;rw [(df.hasFDerivAt.smul dv.hasFDerivAt).fderiv];simp [add_comm]

/-- Differentiate a Cartesian inner product of fields on a two-parameter patch. -/
theorem surface_partial_dot {f g : P→V} {z : P} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z)
    (i : Fin 2) : surfacePartial i (fun t=>dot (f t) (g t)) z=
    dot (surfacePartial i f z) (g z)+dot (f z) (surfacePartial i g z) := by
  have comp (v : P→V) (d : DifferentiableAt ℝ v z) (j : Fin 3) :
      fderiv ℝ (fun t=>v t j) z (basisVector i)=surfacePartial i v z j:=by
    exact DFunLike.congr_fun (((ContinuousLinearMap.proj j : V→L[ℝ]ℝ).hasFDerivAt.comp z d.hasFDerivAt).fderiv) _
  have h (j : Fin 3):=(differentiableAt_pi.mp df j).hasFDerivAt.mul (differentiableAt_pi.mp dg j).hasFDerivAt
  change fderiv ℝ (fun t=>∑ j,f t j*g t j) z (basisVector i)=_
  rw [fderiv_sum (fun j _=>(h j).differentiableAt),ContinuousLinearMap.sum_apply]
  unfold dot;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _
  rw [(h j).fderiv];simp [comp f df,comp g dg,mul_comm,add_comm]

/-- Data of a regular orthogonal principal-coordinate surface patch at two fixed
principal curvatures. The two positive coordinate speeds can vary independently.
The third member of the orthonormal frame is its unit normal. -/
structure ConstantPrincipalNet (U : Set P) (X : P→V) (e : Fin 3→P→V) (h : Fin 2→P→ℝ)
    (k : Fin 2→ℝ) : Prop where
  position : ∀ z∈U,ContDiffAt ℝ 2 X z
  frame : ∀ i z,z∈U → ContDiffAt ℝ 2 (e i) z
  speed : ∀ i z,z∈U → DifferentiableAt ℝ (h i) z ∧ 0<h i z
  unit : ∀ z∈U,gram (fun i=>e i z) (fun _=>1)
  tangent : ∀ i z,z∈U → surfacePartial i X z=h i z • e i.castSucc z
  shape : ∀ i z,z∈U → surfacePartial i (e 2) z=(-k i) • surfacePartial i X z

end
end Ericksen.Variable
