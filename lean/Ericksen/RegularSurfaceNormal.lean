import Ericksen.MeasuredFormCurvatures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The oriented area normal of the two actual parameter columns. -/
def surfaceAreaVector (X : P→V) (z : P) : V := crossProduct (surfacePartial 0 X z) (surfacePartial 1 X z)

/-- The oriented unit normal determined by the position map alone. -/
def surfaceUnitNormal (X : P→V) (z : P) : V :=
  (Real.sqrt (dot (surfaceAreaVector X z) (surfaceAreaVector X z)))⁻¹ • surfaceAreaVector X z

/-- The metric determinant is squared area. -/
theorem surface_gram_area (D : P→L[ℝ]V) :
    (surfacePairMatrix D D).det=dot (crossProduct (D (basisVector 0)) (D (basisVector 1)))
      (crossProduct (D (basisVector 0)) (D (basisVector 1))) := by
  change _=dotProduct _ _
  rw [cross_dot_cross,det_fin_two]
  rfl

/-- Rank two at a mark is equivalent to strict positivity of the measured
first-form determinant. Neither orthogonality nor unit speed is assumed. -/
theorem surface_metric_positive_iff (D : P→L[ℝ]V) :
    0<(surfacePairMatrix D D).det ↔ Function.Injective D := by
  constructor
  · intro pos
    have inv : Function.Injective (surfacePairMatrix D D).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr pos.ne'))
    intro x y eq
    apply inv;funext i
    have read (t : P) : dot (D (basisVector i)) (D t)=((surfacePairMatrix D D).mulVec t) i := by
      rw [surface_pair_evaluate];simp [dotProduct,basisVector]
    rw [←read,←read,eq]
  · intro rank
    have a : D (basisVector 0)≠0 := fun h=>by
      have eq:=rank (h.trans (map_zero D).symm)
      simpa [basisVector] using congrFun eq 0
    have lin : LinearIndependent ℝ ![D (basisVector 0),D (basisVector 1)] :=
      (LinearIndependent.pair_iff' a).mpr fun t h=>by
        have eq:=rank (show D (t • basisVector 0)=D (basisVector 1) by rw [map_smul];exact h)
        simpa [basisVector] using congrFun eq 1
    rw [surface_gram_area]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) fun eq=>
      (crossProduct_ne_zero_iff_linearIndependent.mpr lin) (dotProduct_self_eq_zero.mp eq.symm)

/-- Any differentiable immersion of class C¹ at a mark stays immersed
on a neighborhood of that mark. -/
theorem surface_rank_near {X : P→V} {z : P} (sx : ContDiffAt ℝ 1 X z)
    (rank : Function.Injective (fderiv ℝ X z)) : ∀ᶠ y in 𝓝 z,Function.Injective (fderiv ℝ X y) := by
  let D (y : P):=fderiv ℝ X y
  have sd : ContDiffAt ℝ 0 D z := sx.fderiv_right (m:=0) (by decide)
  have c (i) : ContDiffAt ℝ 0 (fun y=>D y (basisVector i)) z:=sd.clm_apply contDiffAt_const
  have gram (i j) : ContinuousAt (fun y=>surfacePairMatrix (D y) (D y) i j) z :=
    ((lower.contDiff.contDiffAt.comp z (c i)).clm_apply (c j)).continuousAt
  have cont : ContinuousAt (fun y=>(surfacePairMatrix (D y) (D y)).det) z := by
    simp only [det_fin_two];exact ((gram 0 0).mul (gram 1 1)).sub ((gram 0 1).mul (gram 1 0))
  exact (cont.eventually (lt_mem_nhds ((surface_metric_positive_iff _).mpr rank))).mono fun y hy=>(surface_metric_positive_iff _).mp hy

/-- The oriented normal built from the immersion loses just the one
derivative used to form its tangent columns. At a regular mark it has
unit length nearby and annihilates every actual tangent vector. -/
theorem surface_unit_normal_regular {m : WithTop ℕ∞} {X : P→V} {z : P}
    (sx : ContDiffAt ℝ (m+1) X z) (rank : Function.Injective (fderiv ℝ X z)) :
    ContDiffAt ℝ m (surfaceUnitNormal X) z ∧ ∀ᶠ y in 𝓝 z,
      dot (surfaceUnitNormal X y) (surfaceUnitNormal X y)=1 ∧
      ∀ t,dot (surfaceUnitNormal X y) (fderiv ℝ X y t)=0 := by
  have part (i) : ContDiffAt ℝ m (surfacePartial i X) z :=
    (sx.fderiv_right (m:=m) le_rfl).clm_apply contDiffAt_const
  have area : ContDiffAt ℝ m (surfaceAreaVector X) z := by
    have a:=contDiffAt_pi.mp (part 0);have b:=contDiffAt_pi.mp (part 1)
    apply contDiffAt_pi.mpr;intro i;fin_cases i <;> exact ((a _).mul (b _)).sub ((a _).mul (b _))
  let H (y : P):=dot (surfaceAreaVector X y) (surfaceAreaVector X y)
  have sh : ContDiffAt ℝ m H z:=(lower.contDiff.contDiffAt.comp z area).clm_apply area
  have pos : 0<H z := by
    simpa only [H,surfaceAreaVector,surfacePartial,←surface_gram_area (fderiv ℝ X z)] using (surface_metric_positive_iff _).mpr rank
  refine ⟨((sh.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne').smul area,?_⟩
  filter_upwards [sh.continuousAt.eventually (lt_mem_nhds pos)] with y hy
  have hp : 0<H y:=hy
  have orth (t : P) : dot (surfaceAreaVector X y) (fderiv ℝ X y t)=0 := by
    conv_lhs => arg 2;arg 2;rw [←surface_parameter_sum t]
    simp only [Fin.sum_univ_two,map_add,map_smul]
    change dotProduct _ (_+_)=0
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    have a : dotProduct (surfaceAreaVector X y) (surfacePartial 0 X y)=0 := (dotProduct_comm ..).trans (dot_self_cross ..)
    have b : dotProduct (surfaceAreaVector X y) (surfacePartial 1 X y)=0 := (dotProduct_comm ..).trans (dot_cross_self ..)
    change t 0 • dotProduct (surfaceAreaVector X y) (surfacePartial 0 X y)+t 1 • dotProduct (surfaceAreaVector X y) (surfacePartial 1 X y)=0
    rw [a,b,smul_zero,smul_zero,add_zero]
  constructor
  · change dotProduct (_ • _) (_ • _)=1
    rw [smul_dotProduct,dotProduct_smul]
    change (Real.sqrt (H y))⁻¹*((Real.sqrt (H y))⁻¹*H y)=1
    rw [←Real.sq_sqrt hp.le];field_simp [(Real.sqrt_pos.mpr hp).ne']
  · intro t
    change dotProduct (_ • _) _=0
    rw [smul_dotProduct,show dotProduct (surfaceAreaVector X y) _=0 from orth t,smul_zero]

end
end Ericksen.Variable
