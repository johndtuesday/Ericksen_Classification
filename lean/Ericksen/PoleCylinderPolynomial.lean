import Ericksen.PoleDistanceCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The two entries in the first row of a cylindrical transverse tensor after
multiplication by the squared distance to its axis. These expressions are
polynomials in the unposed horizontal coordinates, including at the center. -/
def poleBlockNumerator (M : Mat) (a b : ℝ) (i : Fin 2) : ℝ :=
  ![a^2*M 0 0-a*b*(M 0 1+M 1 0)+b^2*M 1 1,
    a*b*(M 0 0-M 1 1)+a^2*M 0 1-b^2*M 1 0] i

/-- Read one horizontal tensor entry after undoing the rigid orientation. -/
def poleBlockEntry (g : Motion) (T : Mat) (i : Fin 2) : ℝ :=
  (g.Q.transpose*T*g.Q) 0 i.castSucc

/-- Cancelling the outer pose leaves the conjugation by the cylindrical rotation. -/
theorem pole_block_unpose (g : Motion) (M : Mat) (θ : ℝ) (i : Fin 2) :
    poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g θ) M) i=
      (BlockStress.conjugate (F3.rotation θ) M) 0 i.castSucc := by
  unfold poleBlockEntry
  have eq : g.Q.transpose*(BlockStress.conjugate (posedPolarFrame g θ) M)*g.Q=BlockStress.conjugate (F3.rotation θ) M:=by
    simp only [posedPolarFrame,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc,g.orthogonal,mul_one]
    rw [←Matrix.mul_assoc g.Q.transpose g.Q,g.orthogonal,one_mul]
  rw [eq]

/-- The cleared polar identity holds for the actual rotating block, at every
radius and angle, and does not depend on a choice of angular branch. -/
theorem pole_block_polynomial (g : Motion) (M : Mat) (r θ : ℝ) (i : Fin 2) :
    ((r*Real.cos θ)^2+(r*Real.sin θ)^2)*poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g θ) M) i=
      poleBlockNumerator M (r*Real.cos θ) (r*Real.sin θ) i := by
  have tr : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2:=by nlinarith [congrArg (fun z : ℝ=>r^2*z) (Real.sin_sq_add_cos_sq θ)]
  rw [tr,pole_block_unpose];fin_cases i <;> simp [poleBlockNumerator,BlockStress.conjugate,F3.rotation,Matrix.mul_apply,Fin.sum_univ_three,vecMul,dotProduct] <;> ring

/-- Anisotropy is detected by the unposed first horizontal row at angles zero
and a quarter turn, including a symmetric pure-shear block. -/
theorem pole_block_quarter_entries (g : Motion) (M : Mat) (sym : M 1 0=M 0 1)
    (eq : ∀ i,poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g 0) M) i=
      poleBlockEntry g (BlockStress.conjugate (posedPolarFrame g (Real.pi/2)) M) i) :
    M 0 0=M 1 1 ∧ M 0 1=0 := by
  have a:=eq 0;have b:=eq 1
  simp only [pole_block_unpose] at a b
  simp [BlockStress.conjugate,F3.rotation,Matrix.mul_apply,Fin.sum_univ_three,vecMul,dotProduct,sym] at a b
  exact ⟨a,by linarith⟩

/-- The cleared identities are analytic on the entire label space for an analytic
tensor, even if the candidate axis crosses its physical image. -/
theorem pole_block_residual_analytic (g : Motion) (M : Mat) (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ)
    (i : Fin 2) (x : V) :
    AnalyticAt ℝ (fun y=>let z:=g.undo (tubeLogPosition y)
      (z 0^2+z 1^2)*poleBlockEntry g (L y) i-poleBlockNumerator M (z 0) (z 1) i) x := by
  let z:=fun y=>g.undo (tubeLogPosition y)
  have az : AnalyticAt ℝ z x:=((Cartesian.linear g.Q.transpose).analyticAt _).comp ((pole_log_position_analytic x).sub analyticAt_const)
  have coord (j : Fin 3):= ((ContinuousLinearMap.proj j : V→L[ℝ]ℝ).analyticAt _).comp az
  have entry (a b : Fin 3) : AnalyticAt ℝ (fun y=>L y a b) x:=analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (an x trivial) a) b
  have read : AnalyticAt ℝ (fun y=>poleBlockEntry g (L y) i) x:=
    Finset.univ.analyticAt_sum fun k _=>(Finset.univ.analyticAt_sum fun j _=>(analyticAt_const (v:=g.Q.transpose 0 j)).mul (entry j k)).mul (analyticAt_const (v:=g.Q k i.castSucc))
  have a : AnalyticAt ℝ (fun y=>z y 0) x:=coord 0
  have b : AnalyticAt ℝ (fun y=>z y 1) x:=coord 1
  have num : AnalyticAt ℝ (fun y=>poleBlockNumerator M (z y 0) (z y 1) i) x:=by
    fin_cases i
    · exact (((a.pow 2).mul analyticAt_const).sub ((a.mul b).mul analyticAt_const)).add ((b.pow 2).mul analyticAt_const)
    · exact (((a.mul b).mul analyticAt_const).add ((a.pow 2).mul analyticAt_const)).sub ((b.pow 2).mul analyticAt_const)
  exact (((a.pow 2).add (b.pow 2)).mul read).sub num

end
end Ericksen.Plane.Dilation
