import Ericksen.ScrewTailSpectralOrbit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Phase Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- Quadratic value of the i-th true material spectral projector on the
corresponding fixed reference column. -/
def anchorWeight (d : V) (Q C : Mat) (i : Fin 3) : ℝ :=
  dotProduct (Q.transpose i) ((principalProjector d C i).mulVec (Q.transpose i))

/-- Rows of the positive-projection gauge, indexed by ordered principal label. -/
def anchoredRows (d : V) (Q C : Mat) : Mat := fun i=>recoverColumn d C i (Q.transpose i)

/-- Each fixed-anchor test is polynomial and continuous throughout tensor space. -/
theorem anchor_weight_continuous (d : V) (Q : Mat) (i : Fin 3) :
    Continuous (fun C : Mat => anchorWeight d Q C i) := by
  have pc : Continuous (fun C : Mat => principalProjector d C i) :=
    ((continuous_const.smul continuous_id).add (continuous_const.smul continuous_id.matrix_adjugate)).add continuous_const
  change Continuous (fun C : Mat => ∑ j,(Q.transpose i j)*(∑ k,principalProjector d C i j k*Q.transpose i k))
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_finset_sum _ fun k _ =>
    (((continuous_apply k).comp ((continuous_apply j).comp pc)).mul continuous_const))

/-- On the positive projection chart the complete signed frame is continuous
as a function of the measured tensor alone. -/
theorem anchored_rows_continuous_at (d : V) (Q C : Mat) (good : ∀ i,0<anchorWeight d Q C i) :
    ContinuousAt (anchoredRows d Q) C :=
  continuousAt_pi.mpr fun i => (recover_column_analytic d i (Q.transpose i) C (good i)).continuousAt

/-- At the reference cylinder all anchor tests have value one and all recovered
rows are exactly the chosen reference eigenvectors. -/
theorem anchor_at_reference (d : V) (inj : Function.Injective d) (Q : Mat) (unit : Q.transpose*Q=1) :
    (∀ i,anchorWeight d Q (BlockStress.conjugate Q (diagonal d)) i=1) ∧
    anchoredRows d Q (BlockStress.conjugate Q (diagonal d))=Q.transpose := by
  have own (i : Fin 3) : dotProduct (Q.transpose i) (Q.transpose i)=1 := by
    simpa [mul_apply,dotProduct] using congrArg (fun N : Mat=>N i i) unit
  constructor
  · intro i
    simp [anchorWeight,filtered_anchor d inj Q unit,own i]
  · funext i
    exact recover_on_hemisphere d inj Q unit i _ (by rw [own]; norm_num)

/-- At a true tensor in the projection chart, the recovered rows constitute
an orthonormal eigenframe for the actual ordered eigenvalues. Every signed
row has strictly positive component along its reference eigenvector. -/
theorem anchored_rows_spectral {d : V} (inj : Function.Injective d) (Q C : Mat)
    (orbit : ∃ W : Mat,W.transpose*W=1 ∧ C=BlockStress.conjugate W (diagonal d))
    (good : ∀ i,0<anchorWeight d Q C i) :
    let E := anchoredRows d Q C
    E*E.transpose=1 ∧ C*E.transpose=E.transpose*diagonal d ∧
      ∀ i,0<dotProduct (E i) (Q.transpose i) := by
  obtain ⟨W,unit,rfl⟩ := orbit
  let a (i : Fin 3) := dotProduct (W.transpose i) (Q.transpose i)
  let b (i : Fin 3) := (Real.sqrt (a i^2))⁻¹*a i
  have quad (i : Fin 3) : anchorWeight d Q (BlockStress.conjugate W (diagonal d)) i=a i^2 := by
    simp only [anchorWeight,filtered_anchor d inj W unit,dotProduct_smul,smul_eq_mul]
    rw [dotProduct_comm (Q.transpose i)]
    change a i*a i=a i^2; ring
  have nz (i : Fin 3) : a i≠0 := by
    have p := good i
    rw [quad] at p
    exact fun e=>by simp [e] at p
  have sgn (i : Fin 3) : b i*b i=1 := by
    dsimp [b]
    rw [Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne (nz i) with hn|hp
    · rw [abs_of_neg hn]; field_simp [nz i]
    · rw [abs_of_pos hp]; field_simp
  let H := anchoredRows d Q (BlockStress.conjugate W (diagonal d))
  have row (i : Fin 3) : H i=b i • W.transpose i := by
    unfold H anchoredRows recoverColumn
    dsimp only
    rw [show dotProduct (Q.transpose i) ((principalProjector d (BlockStress.conjugate W (diagonal d)) i).mulVec (Q.transpose i))=a i^2 from quad i,
      filtered_anchor d inj W unit,smul_smul]
  have fact : H=diagonal b*W.transpose := by
    ext i j
    change H i j=_
    rw [row]
    simp [diagonal_mul]
  have square : diagonal b*diagonal b=(1 : Mat) := by
    rw [diagonal_mul_diagonal]
    simp [sgn]
  have commute : diagonal d*diagonal b=diagonal b*diagonal d := by
    simp [diagonal_mul_diagonal,mul_comm]
  change H*H.transpose=1 ∧ _*H.transpose=H.transpose*diagonal d ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [fact,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc,
      ←Matrix.mul_assoc W.transpose W,unit,one_mul,square]
  · rw [fact,transpose_mul,transpose_transpose,diagonal_transpose,BlockStress.conjugate,Matrix.mul_assoc,
      ←Matrix.mul_assoc W.transpose W,unit,one_mul,Matrix.mul_assoc,commute,Matrix.mul_assoc]
  · intro i
    change 0<dotProduct (H i) (Q.transpose i)
    rw [row,smul_dotProduct,smul_eq_mul]
    change 0<((Real.sqrt (a i^2))⁻¹*a i)*a i
    rw [mul_assoc,←sq]
    have p : 0<a i^2 := sq_pos_of_ne_zero (nz i)
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr p)) p

end
end Ericksen.Plane.CylinderModes
