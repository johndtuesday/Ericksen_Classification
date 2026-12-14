import Ericksen.MixedInteriorReduction

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Spatial left strain of a local placement, formed from its Cartesian
derivative at the inverse image. This definition does not require a smooth chart. -/
def finiteSpatialStrain (e : PartialHomeomorph V V) (y : V) : Mat :=
  let J := Cartesian.jac (e : V → V) (e.symm y)
  J * J.transpose

/-- A nonsingular measured Jacobian identifies the Fréchet derivative
with an actual continuous linear equivalence. -/
theorem finite_derivative_equiv {F : V→V} {x : V} (df : DifferentiableAt ℝ F x)
    (live : (chartJac F x).det ≠ 0) :
    ∃ i : V ≃L[ℝ] V, fderiv ℝ F x = i.toContinuousLinearMap := by
  let L := fderiv ℝ F x
  have unit : IsUnit (Cartesian.jac F x) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (chartJac_eq df ▸ live))
  have eq : (Cartesian.jac F x).mulVec=L := funext (Cartesian.mat_action _ _)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨eq ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,eq ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv,rfl⟩

/-- C³ regularity of a local placement and a nonsingular derivative
give C³ regularity of the specified topological inverse at its image. -/
theorem finite_inverse_three (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (vol : (chartJac e x).det≠0) :
    ContDiffAt ℝ 3 (e.symm : V→V) (e x) := by
  have df:=sf.differentiableAt (by decide)
  obtain ⟨i,eq⟩:=finite_derivative_equiv df vol
  apply e.contDiffAt_symm (f₀':=i) (e.map_source hx)
  · rw [e.left_inv hx,←eq]; exact df.hasFDerivAt
  · rwa [e.left_inv hx]

/-- The physical strain entries have two derivatives at the image of a
C³ placement. Inverse differentiability is derived from the volume data. -/
theorem finite_strain_two (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (vol : (chartJac e x).det≠0) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun y=>finiteSpatialStrain e y i j) (e x) := by
  have di:=finite_inverse_three e hx sf vol
  have entry (k l : Fin 3) : ContDiffAt ℝ 2 (fun z=>Cartesian.jac (e : V→V) z k l) x :=
    ((ContinuousLinearMap.proj k : V→L[ℝ]ℝ).contDiff.contDiffAt.comp x
      ((sf.fderiv_right (m:=2) (by decide)).clm_apply (contDiffAt_const (c:=basisVector l))))
  have atInv (k l : Fin 3) := ((e.left_inv hx).symm ▸ entry k l : ContDiffAt ℝ 2 _ (e.symm (e x))).comp
    (e x) (di.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
  exact ContDiffAt.sum (s:=Finset.univ) fun l _=>(atInv i l).mul (atInv j l)

/-- Piola's identity identifies the reference Laplacian with the actual
spatial row divergence at finite regularity. Unit determinant is a germ. -/
theorem finite_piola_laplacian (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (vol : ∀ᶠ y in 𝓝 x,(chartJac e y).det=1) :
    placementLaplacian e x=divergence (finiteSpatialStrain e) (e x) := by
  ext i
  let v:=fun y=>finiteSpatialStrain e y i
  have eq : piolaFlux e v =ᶠ[𝓝 x] fun z=>chartJac e z i := by
    filter_upwards [vol,e.open_source.mem_nhds hx,sf.eventually (by decide)] with z det hz smooth
    let J:=chartJac e z
    have col (M : Mat) : M.mulVec (basisVector i)=M.transpose i := by funext j; simp [mulVec,dotProduct,basisVector]
    have spec : finiteSpatialStrain e (e z)=J*J.transpose := by
      simp only [finiteSpatialStrain,e.left_inv hz, J,chartJac_eq (smooth.differentiableAt (by decide))]
    change J.adjugate.mulVec (finiteSpatialStrain e (e z) i)=J i
    rw [spec,show (J*J.transpose) i=(J*J.transpose).mulVec (basisVector i) by
      rw [col,transpose_mul,transpose_transpose],mulVec_mulVec,← Matrix.mul_assoc,adjugate_mul,
      show J.det=1 from det,one_smul,one_mul,col,transpose_transpose]
  have d : vectorDiv (piolaFlux e v) x=vectorDiv (fun z=>chartJac e z i) x := by
    apply Finset.sum_congr rfl;intro j _
    have same : (fun z=>piolaFlux e v z j) =ᶠ[𝓝 x] fun z=>chartJac e z i j := eq.mono fun _ h=>congrFun h j
    exact DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) _
  change vectorDiv (fun z=>chartJac e z i) x=vectorDiv v (e x)
  rw [← d,piola_divergence (sf.of_le (by decide)) (differentiableAt_pi.mpr fun j=>
    (finite_strain_two e hx sf (vol.self_of_nhds ▸ one_ne_zero) i j).differentiableAt (by decide)),vol.self_of_nhds,one_mul]

end
end Ericksen.Variable
