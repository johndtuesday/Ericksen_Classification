import Ericksen.ArbitraryRulerIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
local notation "C" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Reversing both director factors preserves the physical stress projector. -/
theorem director_projector_neg (e : V → V) : Tilt.tensor (-e) (-e)=Tilt.tensor e e := by
  funext y i j; simp [Tilt.tensor]

/-- Reversing a director preserves its helicity, since the Cartesian curl
and the director both reverse. This identity also holds for total derivatives. -/
theorem director_helicity_neg (e : V → V) : directorHelicity (-e)=directorHelicity e := by
  funext x
  have part (i j : Fin 3) : partialD i (fun y=> -(e y j)) x = -partialD i (fun y=>e y j) x := by
    simp only [Pi.neg_apply,partialD,fderiv_neg,ContinuousLinearMap.neg_apply]
  change dot (-e x) (directorCurl (-e) x)=dot (e x) (directorCurl e x)
  have curl : directorCurl (-e) x = -directorCurl e x := by
    ext i; fin_cases i <;> simp [directorCurl,axialCurl,chartJac,part,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [curl];exact neg_dotProduct_neg ..

/-- Under sign reversal the radial reading and the actual horizontal field
both reverse at every point. -/
theorem director_horizontal_neg (Y : Generator 1) (e : V → V) (x : V) :
    along (-e) normRadius x= -along e normRadius x ∧
      directorSphereField Y (-e) x= -directorSphereField Y e x := by
  constructor
  · simp [along]
  · simp [directorSphereField,along]; abel

/-- The area flux reverses pointwise when its Cartesian input reverses. -/
theorem tangent_flux_neg (A : V → V) (U : Mat) (w : ℝ×ℝ) :
    angularQuotientFlux (-A) 0 U 0 w= -angularQuotientFlux A 0 U 0 w := by
  ext <;> simp [angularQuotientFlux,dot,mul_neg,Finset.sum_neg_distrib]

/-- A constant half-turn of a nonvanishing loop preserves its integer index. -/
theorem circle_index_neg {γ : ℝ → ℂ} {k : ℤ} (index : hasCircleIndex γ k) :
    hasCircleIndex (fun t=> -γ t) k := by
  obtain ⟨cg,pg,nz,A,cA,polar,increment⟩:=index
  refine ⟨cg.neg,fun t=>congrArg Neg.neg (pg t),fun t=>neg_ne_zero.mpr (nz t),
    fun t=>A t+Real.pi,cA.add continuous_const,?_,?_⟩
  · intro t
    rw [norm_neg]
    calc
      circleMap 0 ‖γ t‖ (A t+Real.pi) = -circleMap 0 ‖γ t‖ (A t) := by
        simp [circleMap_zero,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
      _ = -γ t := congrArg Neg.neg (polar t)
  · intro t; dsimp only; rw [increment];ring

/-- At a zero on a unit sphere a unit director has nonzero radial
reading, so one of its two signs is strictly outward. -/
theorem director_zero_radial_ne (e : V → V) (Y : Generator 1) {x : V}
    (one : normRadius x=1) (unit : dot (e x) (e x)=1) (zero : directorSphereField Y e x=0) :
    along e normRadius x≠0 := by
  intro h
  have ex : e x=0 := by simpa [directorSphereField,one,h] using zero
  rw [ex] at unit; simp [dot] at unit

end
end Ericksen.Plane.Dilation
