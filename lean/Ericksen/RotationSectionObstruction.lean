import Ericksen.RotationAreaCurrent
import Ericksen.RotationFluxBounds
import Ericksen.SquareFluxObstruction
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local
noncomputable section

/-- An entire C² radius-height map with positive radius cannot pull the
hyperbolic metric back to a Killing Gram form with uniformly positive shares.
The proof integrates the actual height form on source squares. -/
theorem uniform_rotation_section_impossible (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V)
    (reg : ContDiff ℝ 2 P) (pos : ∀ p,0<(P p).1) {b δ : ℝ} (spin : b≠0) (hd : 0<δ)
    (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1)
    (met : ∀ p h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram (s p) h k) : False := by
  let r:=fun p=>(P p).1
  let z:=fun p=>(P p).2
  have cr : ContDiff ℝ 1 r:=contDiff_fst.comp (reg.of_le (by decide))
  have cz : ContDiff ℝ 2 z:=contDiff_snd.comp reg
  have current:=rotation_current_regular r z cr cz pos
  have reading (p h : ℝ × ℝ) :
      planeReading h r p=(fderiv ℝ P p h).1 ∧ planeReading h z p=(fderiv ℝ P p h).2:=by
    have dp:=(reg.differentiable (by decide) p).hasFDerivAt
    exact ⟨DFunLike.congr_fun dp.fst.fderiv h,DFunLike.congr_fun dp.snd.fderiv h⟩
  have bd p:=rotation_normalized_readings P p (s p) hd (share p) (sum p) (pos p) spin (met p)
  refine plane_divergence_obstruction _ _ (contDiff_fst.comp current) (contDiff_snd.comp current)
    (M:=|b|) (c:=b^2*Real.sqrt (δ^3)) (mul_pos (sq_pos_of_ne_zero spin) (Real.sqrt_pos.mpr (by positivity))) ?_ ?_
  · intro p
    simpa [rotationAreaCurrent,neg_div,abs_neg,(reading p _).2,r] using (And.intro (bd p).2.1 (bd p).1)
  · intro p
    simp only [Function.comp_def]
    rw [rotation_current_divergence r z p (cr.differentiable le_rfl p) cz.contDiffAt (pos p),
      (reading p _).1,(reading p _).2,(reading p _).1,(reading p _).2]
    exact (bd p).2.2
end
end Ericksen.OneTwist
