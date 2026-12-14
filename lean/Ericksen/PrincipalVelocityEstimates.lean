import Ericksen.PrincipalVelocityMoments

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- A positive uniform bound for all differences of squared principal stretches. -/
def stretchDifferenceBound (d : V) : ℝ := 1+2*∑ j,|d j|

/-- Every ordered stretch difference is bounded by the same spectrum constant. -/
theorem stretch_difference_bound (d : V) (i j : Fin 3) :
    0<stretchDifferenceBound d ∧ |d j-d i|≤stretchDifferenceBound d := by
  have h (k : Fin 3) := Finset.single_le_sum (f:=fun t=>|d t|) (fun t _=>abs_nonneg _) (Finset.mem_univ k)
  have nn:=Finset.sum_nonneg (s:=Finset.univ) (f:=fun t=>|d t|) (fun t _=>abs_nonneg _)
  unfold stretchDifferenceBound
  exact ⟨by linarith, (abs_sub _ _).trans (by linarith [h i,h j])⟩

/-- Linear strain error and quadratic Rayleigh-quotient error for any
chosen measured principal line. The velocity need not be a similarity. -/
theorem physical_principal_errors {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (v : V) (pv : 0<readingLength v) (i : Fin 3) :
    let C:=pullMetric (placed f.chart) f.chart.base.coords
    let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
    let M:=stretchDifferenceBound d
    readingLength (C.mulVec v-d i • v)≤M*readingLength v*directorSine f v i ∧
      |dotProduct (F v) (F v)/dotProduct v v-d i|≤M*directorSine f v i^2 := by
  intro C F M
  let b:=fun j=>(dotProduct v (materialColumns f f.point j))^2
  let L:=readingLength v
  let a:=directorSine f v i
  let S:=Finset.univ.erase i
  have L2 : dotProduct v v=L^2:=(readingLength_sq _).symm
  have norm : ∑ j,b j=L^2:=(unit_ruler_square_sum _ (marked_director_grams f pos inj).1 v).trans L2
  have transv : ∑ j∈S,b j=L^2*a^2:=marked_transverse_speed f pos inj v pv i
  obtain ⟨energy,error⟩:=marked_velocity_moments f pos inj v i
  have cut (g : Fin 3→ℝ) (z : g i=0) : ∑ j,g j=∑ j∈S,g j:=by
    simpa only [S,z,add_zero] using (Finset.sum_erase_add (s:=Finset.univ) g (Finset.mem_univ i)).symm
  have hM:= (stretch_difference_bound d i i).1
  have bs (j) : 0≤b j:=sq_nonneg _
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hM.le pv.le) (Real.sqrt_nonneg _))
    rw [error,cut _ (by simp),mul_pow,mul_pow]
    change (∑ j∈S,(d j-d i)^2*b j)≤M^2*L^2*a^2
    rw [mul_assoc,←transv,Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _
    have h:=(stretch_difference_bound d i j).2
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2) (bs j)
  · have e : dotProduct (F v) (F v)-d i*L^2=∑ j∈S,(d j-d i)*b j:=by
      rw [←cut _ (by simp),energy,←norm,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro j _;dsimp only [b];ring
    have bd : |dotProduct (F v) (F v)-d i*L^2|≤M*(L^2*a^2):=by
      rw [e,←transv,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun j _=>by rw [abs_mul,abs_of_nonneg (bs j)];exact mul_le_mul_of_nonneg_right (stretch_difference_bound d i j).2 (bs j))
    rw [L2,div_sub' (pow_ne_zero _ pv.ne'),abs_div,abs_of_nonneg (sq_nonneg L)]
    apply (div_le_iff₀ (sq_pos_of_pos pv)).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using bd

end
end Ericksen.Plane.Dilation
