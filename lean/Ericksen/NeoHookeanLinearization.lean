import Ericksen.ReferenceNeoHookeanPressure

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Repeated
noncomputable section

/-- The real mixed system on Cartesian derivative data. The second
placement derivatives enter through their three Laplacians. -/
def mixedResidual (J : Mat) (lap g : V) : V × ℝ :=
  (lap-J.adjugate.transpose.mulVec g,J.det-1)

/-- The determinant is exactly affine along a rank-one first-derivative
variation. Its coefficient is measured with the cofactor, including its transpose. -/
theorem rank_one_volume (J : Mat) (v ξ : V) (e : ℝ) :
    (J+e • vecMulVec v ξ).det=J.det+e*dot v (J.adjugate.transpose.mulVec ξ) := by
  simp [Matrix.det_fin_three,Matrix.adjugate_fin_three,Matrix.mulVec,dot,dotProduct,
    Fin.sum_univ_three,Matrix.vecMulVec,Matrix.add_apply,Matrix.smul_apply,Matrix.transpose_apply]
  ring

/-- Along a rank-one variation all quadratic cofactor terms cancel. -/
theorem rank_one_cofactor (J : Mat) (v ξ : V) (e : ℝ) :
    (J+e • vecMulVec v ξ).adjugate.transpose=J.adjugate.transpose+
      e • ((J+vecMulVec v ξ).adjugate.transpose-J.adjugate.transpose) := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three,Matrix.vecMulVec] <;> ring

/-- The weighted highest-order action is exactly multiplication by the
four-by-four B.18 matrix for the displacement and pressure amplitudes. -/
theorem mixed_symbol_action (J : Mat) (ξ v : V) (p : ℝ) :
    (mixedSymbol (dot ξ ξ) (J.adjugate.transpose.mulVec ξ)).mulVec ![v 0,v 1,v 2,p]=
    ![dot ξ ξ*v 0-p*(J.adjugate.transpose.mulVec ξ) 0,
      dot ξ ξ*v 1-p*(J.adjugate.transpose.mulVec ξ) 1,
      dot ξ ξ*v 2-p*(J.adjugate.transpose.mulVec ξ) 2,dot v (J.adjugate.transpose.mulVec ξ)] := by
  ext i;fin_cases i <;> simp [mixedSymbol,Matrix.mulVec,dot,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

/-- First variation of the actual polynomial equilibrium system. With
pressure amplitude scaled by frequency, the principal force term is
quadratic in frequency, the cofactor correction is linear, and the
volume row is linear. No equilibrium of the background jet is assumed. -/
theorem mixed_residual_linearization (J : Mat) (lap g v ξ : V) (p k : ℝ) :
    let A:=J.adjugate.transpose;let dA:=(J+vecMulVec v ξ).adjugate.transpose-A
    HasDerivAt (fun e : ℝ=>mixedResidual (J+(e*k) • vecMulVec v ξ)
        (lap+(e*k^2*dot ξ ξ) • v) (g+(e*k^2*p) • ξ))
      (k^2 • (dot ξ ξ • v-p • A.mulVec ξ)-k • dA.mulVec g,k*dot v (A.mulVec ξ)) 0 := by
  intro A dA
  let W:=k^2 • (dot ξ ξ • v-p • A.mulVec ξ)-k • dA.mulVec g
  let R:= (k^3*p) • dA.mulVec ξ
  have law (e : ℝ) : mixedResidual (J+(e*k) • vecMulVec v ξ) (lap+(e*k^2*dot ξ ξ) • v) (g+(e*k^2*p) • ξ)=
      ((mixedResidual J lap g).1+e • W-e^2 • R,(mixedResidual J lap g).2+e*(k*dot v (A.mulVec ξ))) := by
    apply Prod.ext
    · change _-(J+(e*k) • vecMulVec v ξ).adjugate.transpose.mulVec _=_
      rw [rank_one_cofactor,add_mulVec,smul_mulVec_assoc,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul]
      ext i;change lap i+e*k^2*dot ξ ξ*v i-((A.mulVec g i+e*k^2*p*A.mulVec ξ i)+e*k*(dA.mulVec g i+e*k^2*p*dA.mulVec ξ i))=
        lap i-A.mulVec g i+e*(k^2*(dot ξ ξ*v i-p*A.mulVec ξ i)-k*dA.mulVec g i)-e^2*(k^3*p*dA.mulVec ξ i)
      ring
    · change (J+(e*k) • vecMulVec v ξ).det-1=_
      rw [rank_one_volume];dsimp [mixedResidual,A];ring
  simp_rw [law]
  have a:=((hasDerivAt_id (0:ℝ)).smul_const W).const_add (mixedResidual J lap g).1
  have b:=(hasDerivAt_pow 2 (0:ℝ)).smul_const R
  have c:=((hasDerivAt_id (0:ℝ)).mul_const (k*dot v (A.mulVec ξ))).const_add (mixedResidual J lap g).2
  simpa [W] using (a.sub b).prodMk c

end
end Ericksen.Variable
