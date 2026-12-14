import Ericksen.PolarPrincipalHessian
import Ericksen.PolarTwistSourceBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Frame Phase Matrix CylinderModes

/-- The three weighted complementary Hessian entries xᵢ = lᵢmᵢ of the
actual placement in its signed material frame at the mark. -/
def physicalMixedEntries {d : V} (f : BasedFrame d) : V :=
  fun i => stretchHessian f i (Spectrum.nextIndex i) (Spectrum.lastIndex i)

/-- Antisymmetrizing the differentiated eigenframe equation identifies
the signed physical helicity with the rational mixed-Hessian expression,
including the orientation sign of the selected material ruler. -/
theorem pole_signed_helicity_mixed {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (i : Fin 3) :
    let p := f.chart.base.coords
    signedRulerVolume (fun a => poleDirector f a p) * directorHelicity (poleDirector f i) p =
      - poleMixedTwist d (physicalMixedEntries f) i := by
  intro p
  let e := poleDirector f
  let D := fun a => e a p
  let j := Spectrum.nextIndex i
  let k := Spectrum.lastIndex i
  let X := physicalMixedEntries f
  have cross : crossProduct (D j) (D k) = signedRulerVolume D • D i := by
    obtain ⟨a,b,c⟩ := unit_ruler_cross_axes D (pole_director_germ pos inj f).self_of_nhds.1
    fin_cases i <;> first | exact a | exact b | exact c
  have area := director_curl_area (pole_director_differentiable pos inj f i) (D j) (D k)
  rw [cross] at area
  change _ = dotProduct (_ • _) _ at area
  rw [smul_dotProduct] at area
  change dotProduct (fderiv ℝ (e i) p (D j)) (D k) - dotProduct (fderiv ℝ (e i) p (D k)) (D j) =
    signedRulerVolume D * directorHelicity (e i) p at area
  have comp (a b c : Fin 3) (ne : a ≠ b) :
      dotProduct (fderiv ℝ (e a) p (D c)) (D b) =
      (stretchHessian f b c a + stretchHessian f a c b) / (d a - d b) := by
    apply (eq_div_iff (sub_ne_zero.mpr (inj.ne ne))).mpr
    rw [mul_comm]; exact pole_connection_hessian f pos inj a b c
  have s₁ : stretchHessian f k j i = X k := by
    fin_cases i <;> first | rfl | exact stretch_hessian_symmetric f _ _ _
  have s₂ : stretchHessian f i j k = X i := rfl
  have s₃ : stretchHessian f j k i = X j := by
    fin_cases i <;> rfl
  have s₄ : stretchHessian f i k j = X i := stretch_hessian_symmetric f _ _ _
  rw [comp i k j (by fin_cases i <;> decide), comp i j k (by fin_cases i <;> decide), s₁, s₂, s₃, s₄] at area
  change signedRulerVolume D * directorHelicity (e i) p =
    - ((X i + X j) / (d i - d j) - (X i + X k) / (d i - d k))
  rw [← area, add_comm (X k), add_comm (X j)]; ring

/-- Frame orientation disappears from the squared physical helicities. -/
theorem pole_helicity_square_mixed {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (i : Fin 3) :
    (directorHelicity (poleDirector f i) f.chart.base.coords)^2 =
      (poleMixedTwist d (physicalMixedEntries f) i)^2 := by
  have h := congrArg (fun t : ℝ => t^2) (pole_signed_helicity_mixed f pos inj i)
  simpa only [mul_pow, neg_sq, signed_ruler_volume_sq _ (pole_director_germ pos inj f).self_of_nhds.1,
    one_mul] using h

/-- Both cyclic mixed-Hessian quadratics are the geometric twist
quadratics on a physical germ of positive simple fixed spectrum. -/
theorem pole_physical_mixed_diagonal {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) :
    let h := fun i => directorHelicity (poleDirector f i) f.chart.base.coords
    poleMixedSource 1 (physicalMixedEntries f) = poleTwistSource d 1 h ∧
    poleMixedSource d (physicalMixedEntries f) = poleTwistSource d d h := by
  dsimp only [poleTwistSource]
  simp only [pole_helicity_square_mixed f pos inj]
  simpa only [Pi.one_apply, one_mul] using pole_pressure_source_diagonal d (physicalMixedEntries f) inj

end
end Ericksen.Plane.Dilation
