import Ericksen.PrincipalFlowRegularity
import Ericksen.AdaptedOrbit
import Ericksen.PrincipalSurfaceCoordinates

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Local Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

private theorem drop_include (p : P) : orbitProjection (sliceMap p)=p := by
  funext i; fin_cases i <;> rfl

/-- A smooth germ on the parameter plane has a joint smooth marked flow.
Time zero fixes every seed, and the differential equation holds on a product
neighborhood, for positive and negative times. -/
theorem principal_planar_flow {a : P→P} {z : P} (h : ContDiffAt ℝ ∞ a z) :
    ∃ F : ℝ×P→P, ContDiffAt ℝ ∞ F (0,z) ∧ (∀ y,F (0,y)=y) ∧
      ∀ᶠ u in 𝓝 ((0:ℝ),z), HasDerivAt (fun t=>F (t,u.2)) (a (F u)) u.1 := by
  let b (x : V) := sliceMap (a (orbitProjection x))
  have reg : ContDiffAt ℝ ∞ b (sliceMap z) :=
    sliceMap.contDiff.contDiffAt.comp _ ((drop_include z ▸ h).comp _ orbitProjection.contDiff.contDiffAt)
  obtain ⟨G,sm,init,ode⟩:=smooth_cartesian_flow reg
  let seed (u : ℝ×P) := (u.1,sliceMap u.2)
  have sr : ContDiff ℝ ∞ seed := contDiff_fst.prodMk (sliceMap.contDiff.comp contDiff_snd)
  refine ⟨fun u=>orbitProjection (G (seed u)),orbitProjection.contDiff.contDiffAt.comp _ (sm.comp (f:=seed) (0,z) sr.contDiffAt),
    fun y=>by simp [seed,init,drop_include],?_⟩
  filter_upwards [sr.continuous.continuousAt.tendsto.eventually ode] with u hu
  simpa only [seed,b,drop_include,Function.comp_def] using
    (orbitProjection.hasFDerivAt.comp_hasDerivAt u.1 hu)

/-- Values on the two standard directions determine a linear map on the
parameter plane; nonzero column determinant makes the map an equivalence. -/
theorem planar_column_equiv (D : P→L[ℝ] P) {a b : P}
    (ha : D (basisVector 0)=a) (hb : D (basisVector 1)=b)
    (det : a 0*b 1-a 1*b 0≠0) : ∃ A : P≃L[ℝ]P,(A : P→L[ℝ]P)=D := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0,b 0;a 1,b 1]
  have unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (by simpa [M,Matrix.det_fin_two,mul_comm] using det))
  have act : M.mulVec=D := by
    funext x
    have decomp : x=x 0 • basisVector 0+x 1 • basisVector 1 := by
      ext i;fin_cases i <;> simp [basisVector]
    conv_rhs => arg 2;rw [decomp]
    rw [map_add,map_smul,map_smul,ha,hb]
    funext i;fin_cases i <;> simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]; ring
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨act ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
    act ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv,rfl⟩

/-- The time derivative of a parametrization along a translated coordinate
line is its Fréchet derivative on the corresponding coordinate vector. -/
theorem planar_line_partial {g : P→P} {u : P} (d : DifferentiableAt ℝ g u) (i : Fin 2) :
    HasDerivAt (fun t : ℝ=>g (u+t • basisVector i)) (surfacePartial i g u) 0 := by
  have dl : HasDerivAt (fun t : ℝ=>u+t • basisVector i) (basisVector i) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) u).add ((hasDerivAt_id (0:ℝ)).smul_const (basisVector i : P))
  have dh : HasFDerivAt g (fderiv ℝ g u) (u+(0:ℝ) • basisVector i) := by simpa using d.hasFDerivAt
  simpa [Function.comp_def,surfacePartial] using (dh.comp_hasDerivAt 0 dl)

end
end Ericksen.Variable
