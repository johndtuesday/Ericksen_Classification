import Ericksen.PolarCylindricalSpectralAngle
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Taking three-dimensional cofactors preserves smooth dependence on arbitrary real parameters. -/
theorem pole_smooth_cofactor_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Mat} (sm : ∀ a b,ContDiff ℝ 2 (fun z => F z a b)) (a b : Fin 3) :
    ContDiff ℝ 2 (fun z => (F z).adjugate a b) := by
  fin_cases a <;> fin_cases b <;>
    simp only [adjugate_fin_three,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
    first | exact ((sm ..).mul (sm ..)).sub ((sm ..).mul (sm ..)) | exact ((sm ..).mul (sm ..)).neg.add ((sm ..).mul (sm ..))

/-- Every entry of the de-rotated spectral projector is jointly C² in
azimuth and the nine tracked strain entries, even for singular matrices. -/
theorem pole_spectral_reading_smooth (d : V) (j a b : Fin 3) :
    ContDiff ℝ 2 (fun z => poleSpectralReading d j z a b) := by
  let X:=ℝ × (Fin 3 → V)
  have coord (i k : Fin 3) : ContDiff ℝ 2 (fun z : X => z.2 i k) :=
    (ContinuousLinearMap.proj k : V →L[ℝ] ℝ).contDiff.comp
      ((ContinuousLinearMap.proj i : (Fin 3 → V) →L[ℝ] V).contDiff.comp contDiff_snd)
  have rot (i k : Fin 3) : ContDiff ℝ 2 (fun z : X => F3.rotation z.1 i k) := by
    fin_cases i <;> fin_cases k <;> simp [F3.rotation] <;> first | exact Real.contDiff_cos.comp contDiff_fst | exact Real.contDiff_sin.comp contDiff_fst | exact (Real.contDiff_sin.comp contDiff_fst).neg | exact contDiff_const
  have mul' {F G : X → Mat} (f : ∀ a b,ContDiff ℝ 2 (fun z => F z a b))
      (g : ∀ a b,ContDiff ℝ 2 (fun z => G z a b)) (a b : Fin 3) : ContDiff ℝ 2 (fun z => (F z*G z) a b) :=
    by simpa only [mul_apply] using ContDiff.sum (s:=Finset.univ) (fun k _ => (f a k).mul (g k b))
  let C (z : X) := poleCylTensor z.1 z.2
  have c (i k) : ContDiff ℝ 2 (fun z => C z i k) :=
    mul' (F:=fun z => (F3.rotation z.1).transpose * (show Mat from z.2)) (G:=fun z => F3.rotation z.1)
      (mul' (F:=fun z => (F3.rotation z.1).transpose) (G:=fun z => z.2) (fun i k => rot k i) coord) rot i k
  have cof := pole_smooth_cofactor_entries (F:=C) c
  have cof₂ := pole_smooth_cofactor_entries (F:=fun z => (C z).adjugate) cof
  exact ((contDiff_const.mul (cof a b)).add (contDiff_const.mul (cof₂ a b))).add contDiff_const

/-- The trace and angle observable have the regularity required for
first-jet convergence at any limit with a nonzero horizontal projection. -/
theorem pole_spectral_ratio_regular (d : V) (j : Fin 3) (z : ℝ × (Fin 3 → V)) :
    ContDiff ℝ 2 (fun q => poleLineTrace (poleSpectralReading d j q)) ∧
    (poleLineTrace (poleSpectralReading d j z)≠0 →
      ContDiffAt ℝ 2 (fun q => poleDyadRatio (poleSpectralReading d j q)) z) := by
  have sm := pole_spectral_reading_smooth d j
  have trace := (sm 0 0).add (sm 1 1)
  refine ⟨trace,fun ne => ?_⟩
  have cx : ContDiff ℝ 2 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have realpart := (cx.comp ((sm 0 0).sub (sm 1 1))).contDiffAt (x:=z)
  have imagpart := (cx.comp ((sm 0 1).add (sm 1 0))).contDiffAt (x:=z)
  have den := (cx.comp trace).contDiffAt (x:=z)
  simpa only [poleDyadRatio,div_eq_mul_inv] using (realpart.add ((contDiffAt_const (c:=Complex.I)).mul imagpart)).mul (den.inv (Complex.ofReal_ne_zero.mpr ne))
end
end Ericksen.Plane.Dilation
