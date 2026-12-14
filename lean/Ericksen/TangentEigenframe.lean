import Ericksen.TangentStrain
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix

def stateAxes (d : Vec 3) (X : RulerData) : Mat := fun i j => X.2.1 j i / Real.sqrt (d j)

theorem state_axes_analytic (d : Vec 3) (i j : Fin 3) :
    AnalyticOnNhd ℝ (fun z => stateAxes d z i j) univ := by
  intro x _
  have h : AnalyticAt ℝ (fun z : RulerData => z.2.1) x := analyticAt_fst.comp analyticAt_snd
  have k := ((ContinuousLinearMap.proj j : RulerColumns →L[ℝ] V).analyticAt _).comp h
  simp only [stateAxes,div_eq_mul_inv]
  exact (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp k).mul analyticAt_const

theorem AnalyticTranslationTangent.spectrum {d box g s t} (q : AnalyticTranslationTangent (d := d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) :
    ∀ y∈box.domain, let X := rayEndpoint box.flow q.base y; let U := stateAxes d X
      U.det=1 ∧ U.transpose*U=1 ∧ stateStrain d X=BlockStress.conjugate U (diagonal d) := by
  let f := fun n => g (q.index n)
  let U := stateAxes d
  have physical (n) : ∀ᶠ z in 𝓝 (0:V), let X := (f n).readings z
      (U X).det=1 ∧ (U X).transpose*U X=1 ∧ stateStrain d X=BlockStress.conjugate (U X) (diagonal d) := by
    let a := f n
    let D := undilate a.point a.scale
    have ct : Continuous D := continuous_const.add (continuous_const.smul continuous_id)
    have pull : Tendsto D (𝓝 0) (𝓝 a.point) := by simpa [D,undilate] using (ct.continuousAt (x := (0:V))).tendsto
    filter_upwards [pull.eventually a.frame,a.strain_germ pos inj (nz _)] with z fr st
    have ux : U (a.readings z)=a.axes (D z) := by
      ext i j
      change a.axes (D z) i j * Real.sqrt (d j) / Real.sqrt (d j) = _
      exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (pos _)).ne'
    dsimp only; change (U (a.readings z)).det=1 ∧ _; rw [ux]
    exact ⟨fr.1,fr.2.1,st.2.1.trans fr.2.2.1⟩
  let pass := @analytic_identity_limit ℝ _ _ _ d box pos inj f (fun n => nz _) q.extension q.base q.normalized q.initial_limit
  have ax (x i j) := state_axes_analytic d i j x trivial
  have det := pass _ (fun x _ => det_analytic_of_entries (ax x)) 1 (fun n => (physical n).mono fun _ e => e.1)
  have ort (i j : Fin 3) := pass (fun X => ((U X).transpose*U X) i j)
    (fun x _ => Finset.univ.analyticAt_sum fun k _ => (ax x k i).mul (ax x k j))
    ((1:Mat) i j) (fun n => (physical n).mono fun _ e => congrFun (congrFun e.2.1 i) j)
  have str (i j : Fin 3) := pass (fun X => stateStrain d X i j - BlockStress.conjugate (U X) (diagonal d) i j)
    (fun x _ => ((strain_entries_analytic d i j).1 x trivial).sub
      (Finset.univ.analyticAt_sum fun k _ => (Finset.univ.analyticAt_sum fun l _ =>
        (ax x i l).mul (analyticAt_const (v := diagonal d l k))).mul (ax x j k))) 0
    (fun n => (physical n).mono fun _ e => sub_eq_zero.mpr (congrFun (congrFun e.2.2 i) j))
  intro y hy; exact ⟨det y hy,Matrix.ext (fun i j => ort i j y hy),Matrix.ext (fun i j => sub_eq_zero.mp (str i j y hy))⟩
end
end Ericksen.Frame
