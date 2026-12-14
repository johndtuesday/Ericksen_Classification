import Ericksen.ProperPoleHeight
import Ericksen.RealAnalyticPrimitive
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- A nonvanishing real analytic germ has one constant sign and a positive
analytic square-root factor. Its square gives the signed original germ. -/
theorem pole_signed_root {q : ℝ → ℝ} {s : ℝ} (aq : AnalyticAt ℝ q s) (nz : q s≠0) :
    ∃ e : ℝ,∃ h : ℝ → ℝ,e^2=1 ∧ AnalyticAt ℝ h s ∧ ∀ᶠ t in 𝓝 s,0<h t ∧ q t=e*(h t)^2 := by
  obtain ⟨e,sg,pos⟩ : ∃ e : ℝ,e^2=1 ∧ 0<e*q s := by
    rcases lt_or_gt_of_ne nz with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  let h:=fun t=>Real.exp (Real.log (e*q t)/2)
  have a : AnalyticAt ℝ (fun t=>e*q t) s := analyticAt_const.mul aq
  refine ⟨e,h,sg,analyticAt_rexp.comp (f:=fun t=>Real.log (e*q t)/2) (((analyticAt_log pos).comp (f:=fun t=>e*q t) a).div analyticAt_const (by norm_num)),?_⟩
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds pos)] with t ht
  refine ⟨Real.exp_pos _,?_⟩
  have sq : (h t)^2=e*q t := by
    dsimp only [h]
    rw [pow_two,←Real.exp_add,show Real.log (e*q t)/2+Real.log (e*q t)/2=Real.log (e*q t) by ring,Real.exp_log ht]
  rw [sq];linear_combination -q t*sg

/-- One analytic clock on the physical neighborhood normalizes the lapse
gradient on every nearby leaf. Its derivative is strictly positive and its
square equals the absolute signed norm, including in Lorentz signature. -/
theorem nonnull_pole_clock {L : Fin 3 → V → ℝ} {t p : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (reg : ∀ k,AnalyticAt ℝ (L k) p) (hess : ∀ᶠ y in 𝓝 p,netPoleHessianZero L t n i j y)
    (nonnull : netLapseNorm L t n i j p≠0) :
    ∃ e : ℝ,∃ h T : ℝ → ℝ,e^2=1 ∧ AnalyticAt ℝ h (p n) ∧ AnalyticAt ℝ T (p n) ∧
      (∀ᶠ s in 𝓝 (p n),0<h s ∧ HasDerivAt T (h s) s) ∧
      ∀ᶠ y in 𝓝 p,netLapseNorm L t n i j y=e*(h (y n))^2 := by
  have an : AnalyticAt ℝ (netLapseNorm L t n i j) p := (analyticAt_const.mul ((pole_lapse_reading_analytic reg n i).pow 2)).add
    (analyticAt_const.mul ((pole_lapse_reading_analytic reg n j).pow 2))
  have regs:=eventually_all.mpr (fun k=>(reg k).eventually_analyticAt)
  have flat : ∀ᶠ y in 𝓝 p,pd i (netLapseNorm L t n i j) y=0 ∧ pd j (netLapseNorm L t n i j) y=0 := by
    filter_upwards [regs,hess] with y sm par
    have flip : netLapseNorm L t n i j=netLapseNorm L t n j i := by funext z;exact add_comm _ _
    exact ⟨net_lapse_norm_stationary ij ni nj nz (fun k=>(sm k).contDiffAt) (par 0 0) (par 0 1),
      flip ▸ net_lapse_norm_stationary ij.symm nj ni nz (fun k=>(sm k).contDiffAt) (par 1 1) (par 1 0)⟩
  obtain ⟨q,aq,factor⟩:=pole_function_of_time ij ni nj an (flat.mono fun _ h=>h.1) (flat.mono fun _ h=>h.2)
  obtain ⟨e,h,sg,ah,read⟩:=pole_signed_root aq (factor.self_of_nhds ▸ nonnull)
  obtain ⟨T,aT,dt⟩:=analytic_primitive_germ ah
  refine ⟨e,h,T,sg,ah,aT,read.and dt |>.mono (fun _ u=>⟨u.1.1,u.2⟩),?_⟩
  filter_upwards [factor,((continuous_apply n).continuousAt (x:=p)).tendsto.eventually read] with y hy hy'
  exact hy.trans hy'.2
end
end Ericksen.OneTwist
