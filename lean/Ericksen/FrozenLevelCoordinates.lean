import Ericksen.ImmersedLeafCompatibility
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- A diagonal affine parametrization through a specified physical coordinate
mark. A zero third multiplier holds the invariant level exactly fixed. -/
def levelReparam (k z t : V) : V := z+(linear (diagonal k)) (t-z)

/-- The derivative columns of the parameter change are the corresponding
scaled basis vectors, including directions with zero scale. -/
theorem level_reparam_derivative (k z t : V) :
    HasFDerivAt (levelReparam k z) (linear (diagonal k)) t ∧
      ∀ i,linear (diagonal k) (basisVector i)=k i • basisVector i := by
  constructor
  · exact (((linear (diagonal k)).hasFDerivAt.comp t ((hasFDerivAt_id t).sub_const z)).const_add z)
  intro i;ext j;by_cases h : j=i <;> simp [linear_apply,diagonal_mulVec_single,basisVector,h,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

/-- Reparametrization of first Cartesian partial derivatives on a level. -/
theorem reparam_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E}
    (k z t : V) (df : DifferentiableAt ℝ f (levelReparam k z t)) (i : Fin 3) :
    pd i (f ∘ levelReparam k z) t=k i • pd i f (levelReparam k z t) := by
  have h:=level_reparam_derivative k z t
  unfold pd;rw [fderiv_comp t df h.1.differentiableAt,ContinuousLinearMap.comp_apply,h.1.fderiv,h.2,map_smul]

/-- The two scale factors in a second Cartesian partial derivative multiply.
There is no term from the second derivative of the affine change. -/
theorem reparam_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E}
    (k z t : V) (sf : ContDiffAt ℝ 2 f (levelReparam k z t)) (i j : Fin 3) :
    pd i (pd j (f ∘ levelReparam k z)) t=(k j*k i) • pd i (pd j f) (levelReparam k z t) := by
  let R:=levelReparam k z
  have dr:=(level_reparam_derivative k z t).1
  have df:=(normal_pd_regular (k:=1) sf j).differentiableAt (by decide)
  have germ : pd j (f ∘ R) =ᶠ[𝓝 t] fun s=>k j • pd j f (R s) :=
    (dr.continuousAt.tendsto.eventually (sf.eventually (by decide))).mono fun s h=>reparam_partial k z s (h.differentiableAt (by decide)) j
  rw [pd_congr germ]
  have prod := ((df.comp t dr.differentiableAt).hasFDerivAt.const_smul (k j))
  change fderiv ℝ (fun y => k j • (pd j f ∘ R) y) t _=_
  rw [prod.fderiv];change k j • pd i (pd j f ∘ R) t=_
  rw [reparam_partial k z t df,smul_smul]
end
end Ericksen.Variable
