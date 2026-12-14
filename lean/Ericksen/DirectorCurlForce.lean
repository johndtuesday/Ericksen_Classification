import Ericksen.DirectorCurlCalculus

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- Cartesian form of the contraction of the skew derivative with the director. -/
theorem director_skew_contraction (J : Mat) (v : V) :
    J.mulVec v + crossProduct v (axialCurl J) = J.transpose.mulVec v := by
  ext i; fin_cases i <;>
    simp [axialCurl,cross_apply,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] <;> ring

/-- Differentiating the germ of the unit-length constraint makes each Jacobian
column orthogonal to the director at the mark. -/
theorem director_derivative_normal {e : V → V} {x : V} (de : DifferentiableAt ℝ e x)
    (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1) :
    (chartJac e x).transpose.mulVec (e x)=0 := by
  ext j
  let B := fun _ : V=>basisVector j
  have der:=Tilt.dot_derivative B e e de de
  have dz : along B (fun z=>dot (e z) (e z)) x=0 := by simp [along,unit.fderiv_eq]
  rw [dz,show dot (e x) (Tilt.dir B e x)=dot (Tilt.dir B e x) (e x) from dotProduct_comm ..] at der
  rw [chartJac_eq de]
  change dot (Tilt.dir B e x) (e x)=0
  linarith only [der]

/-- The divergence of the unit projector is t e − e × curl e on a unit germ. -/
theorem director_force_from_curl {e : V → V} {x : V} (de : DifferentiableAt ℝ e x)
    (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1) :
    divergence (Tilt.tensor e e) x = vectorDiv e x • e x - crossProduct (e x) (directorCurl e x) := by
  have h:=director_skew_contraction (chartJac e x) (e x)
  rw [director_derivative_normal de unit] at h
  change (chartJac e x).mulVec _+crossProduct _ (directorCurl e x)=0 at h
  rw [chartJac_eq de,mat_action] at h
  rw [Tilt.tensor_force e e de de]; unfold Tilt.dir
  linear_combination (norm := module) h

/-- Curl e plus the projector force crossed with e is exactly the axial
helicity component. This first-order identity needs only a differentiable unit germ. -/
theorem director_force_cross {e : V → V} {x : V} (de : DifferentiableAt ℝ e x)
    (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1) :
    crossProduct (divergence (Tilt.tensor e e) x) (e x) + directorCurl e x =
      directorHelicity e x • e x := by
  have triple (v w : V) (t : ℝ) (hv : dot v v=1) :
      crossProduct (t • v - crossProduct v w) v + w = dot v w • v := by
    simp only [dot,Fin.sum_univ_three] at hv ⊢
    ext i; fin_cases i <;>
      simp [cross_apply,Pi.smul_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] <;>
      first | linear_combination -(w 0)*hv | linear_combination -(w 1)*hv | linear_combination -(w 2)*hv
  rw [director_force_from_curl de unit]
  exact triple (e x) (directorCurl e x) (vectorDiv e x) unit.self_of_nhds

/-- The original differentiable local pressure for a C² director is C²
at the mark, since its actual first derivative is the C¹ projector force. -/
theorem director_pressure_regular {e : V → V} {p : V → ℝ} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (bal : pressureBalances (Tilt.tensor e e) p x) : ContDiffAt ℝ 2 p x := by
  have first := (pressure_iff_primitive _ _ _).mp bal
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨_,⟨_,first,fun _ h=>h⟩,?_⟩
  apply ContDiffAt.sum; intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  apply ContDiffAt.sum; intro j _
  have ent := (contDiffAt_pi.mp reg i).mul (contDiffAt_pi.mp reg j)
  exact (ent.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const

end
end Ericksen.Plane.Dilation
