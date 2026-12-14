import Ericksen.TableEightExpansion

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Euclidean metric dual as a continuous linear operation on
Cartesian force vectors. -/
def cartesianWorkDual : V →L[ℝ] (V →L[ℝ] ℝ) :=
  ∑ i : Fin 3,(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).smulRight (ContinuousLinearMap.proj i : V→L[ℝ]ℝ)

/-- Evaluation gives the physical dot product with the virtual displacement. -/
theorem cartesian_work_dual_apply (v w : V) : cartesianWorkDual v w=dot v w := by
  simp [cartesianWorkDual,dot,ContinuousLinearMap.sum_apply]

/-- Actual work of a stress is the Cartesian dual of its row divergence. -/
theorem force_form_eq_cartesian_dual (T : V→Mat) : forceForm T=cartesianWorkDual ∘ divergence T := by
  funext x;ext w;exact (forceForm_eval T x w).trans (cartesian_work_dual_apply _ _).symm

/-- Vanishing of the Cartesian curl at a point is equivalent to
symmetry of the derivative of the corresponding work form. -/
theorem curl_zero_iff_dual_symmetric {f : V→V} {y : V} (df : DifferentiableAt ℝ f y) :
    Ericksen.Variable.directorCurl f y=0 ↔ ∀ v w : V,
      fderiv ℝ (cartesianWorkDual ∘ f) y v w=fderiv ℝ (cartesianWorkDual ∘ f) y w v := by
  rw [fderiv_comp y cartesianWorkDual.differentiableAt df,cartesianWorkDual.fderiv]
  simp only [ContinuousLinearMap.comp_apply,cartesian_work_dual_apply]
  constructor
  · intro h v w
    have eq:=director_curl_area f y v w;rw [h] at eq
    simpa [dot,sub_eq_zero] using eq
  · intro h
    have zero (i j : Fin 3) : dot (Ericksen.Variable.directorCurl f y) (crossProduct (basisVector i) (basisVector j))=0 := by
      rw [←director_curl_area,h,sub_self]
    have a:=zero 1 2;have b:=zero 2 0;have c:=zero 0 1
    simp [dot,cross_apply,basisVector,Fin.sum_univ_three] at a b c
    ext i;fin_cases i <;> assumption

/-- Local pressure existence is equivalent to zero curl of the actual
divergence on a neighborhood. C¹ force suffices and no global topology
or fixed pressure normalization is imposed. -/
theorem local_pressure_iff_zero_curl {T : V→Mat} {x : V}
    (reg : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 1 (divergence T) y) :
    (∃ p,pressureBalances T p x) ↔
      ∀ᶠ y in 𝓝 x,Ericksen.Variable.directorCurl (divergence T) y=0 := by
  have sm (y : V) (h : ContDiffAt ℝ 1 (divergence T) y) : ContDiffAt ℝ 1 (forceForm T) y := by
    rw [force_form_eq_cartesian_dual];exact cartesianWorkDual.contDiff.contDiffAt.comp y h
  constructor
  · rintro ⟨p,bal⟩
    have law:=(pressure_iff_primitive T p x).mp bal
    filter_upwards [reg,law.eventually_nhds] with y h pr
    apply (curl_zero_iff_dual_symmetric (h.differentiableAt le_rfl)).mpr
    rw [←force_form_eq_cartesian_dual];exact symmetric_of_pressure (sm y h) pr
  · intro curl
    obtain ⟨p,hp⟩:=pressure_of_closed_form (forceForm T) x (by
      filter_upwards [reg,curl] with y h z
      refine ⟨sm y h,?_⟩;rw [force_form_eq_cartesian_dual]
      exact (curl_zero_iff_dual_symmetric (h.differentiableAt le_rfl)).mp z)
    exact ⟨p,(pressure_iff_primitive T p x).mpr hp⟩

end
end Ericksen.Variable
