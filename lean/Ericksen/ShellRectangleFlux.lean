import Ericksen.ShellPoissonMultiplier
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The two angular currents in the signed first energy identity,
expressed with the Cartesian differential on the unwrapped angular plane. -/
def shellCurrents (f : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let d:=fderiv ℝ (Function.uncurry f) z
  let T:=d (1,0);let P:=d (0,1);let S:=Real.sin z.1
  (S*T*P,(1/2:ℝ)*S*(6*f z.1 z.2^2-T^2+((S^2)⁻¹+ω^2)*P^2))

/-- Both energy currents are differentiable at every C² nonpolar mark. -/
theorem shell_currents_diff (f : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ)
    (reg : ContDiffAt ℝ 2 (Function.uncurry f) z) (ns : Real.sin z.1≠0) :
    DifferentiableAt ℝ (shellCurrents f ω) z := by
  let F:=Function.uncurry f
  let S:=fun z : ℝ × ℝ=>Real.sin z.1
  have ds : DifferentiableAt ℝ S z:=Real.differentiableAt_sin.comp z differentiableAt_fst
  have df : DifferentiableAt ℝ F z:=reg.differentiableAt (by decide)
  have gg:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dt:=gg.clm_apply (differentiableAt_const ((1,0) : ℝ × ℝ));have dp:=gg.clm_apply (differentiableAt_const ((0,1) : ℝ × ℝ))
  exact ((ds.mul dt).mul dp).prodMk (((ds.const_mul _).mul (((df.pow 2).const_mul 6 |>.sub (dt.pow 2)).add
    ((((ds.pow 2).inv (pow_ne_zero 2 ns)).add_const (ω^2)).mul (dp.pow 2)))))

/-- The Cartesian divergence of the actual two currents equals the signed
square density under the homogeneous angular equation. -/
theorem shell_current_divergence (f : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ)
    (reg : ContDiffAt ℝ 2 (Function.uncurry f) z) (ns : Real.sin z.1≠0) (eq : shellOperator ω f z.1 z.2=0) :
    fderiv ℝ (fun y=>(shellCurrents f ω y).1) z (1,0)+fderiv ℝ (fun y=>(shellCurrents f ω y).2) z (0,1)=
      5*ω*Real.sin z.1*(deriv (f z.1) z.2)^2 := by
  let T:=fun s t=>deriv (fun a=>f a t) s;let P:=fun s t=>deriv (f s) t
  have xy (s t : ℝ) : HasDerivAt (fun a=>(a,t)) (1,0) s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have yx (s t : ℝ) : HasDerivAt (fun a=>(s,a)) (0,1) t:=(hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have both : ∀ᶠ y in 𝓝 z,
      fderiv ℝ (Function.uncurry f) y (1,0)=T y.1 y.2 ∧ fderiv ℝ (Function.uncurry f) y (0,1)=P y.1 y.2:=by
    filter_upwards [reg.eventually (by norm_num)] with y sy
    have d : HasFDerivAt (Function.uncurry f) _ y:=(sy.differentiableAt (by decide)).hasFDerivAt
    exact ⟨(d.comp_hasDerivAt y.1 (xy y.1 y.2)).deriv.symm,(d.comp_hasDerivAt y.2 (yx y.1 y.2)).deriv.symm⟩
  have d:=shell_currents_diff f ω z reg ns
  have a:=(d.fst.hasFDerivAt.comp_hasDerivAt z.1 (xy z.1 z.2)).deriv
  have b:=(d.snd.hasFDerivAt.comp_hasDerivAt z.2 (yx z.1 z.2)).deriv
  have ta : (fun s=>(shellCurrents f ω (s,z.2)).1) =ᶠ[𝓝 z.1] fun s=>Real.sin s*T s z.2*P s z.2:=by
    filter_upwards [(xy z.1 z.2).continuousAt.tendsto.eventually both] with s hs
    simp only [shellCurrents,hs.1,hs.2]
  have pb : (fun t=>(shellCurrents f ω (z.1,t)).2) =ᶠ[𝓝 z.2] fun t=>
      (1/2:ℝ)*(Real.sin z.1*(6*f z.1 t^2-T z.1 t^2+((Real.sin z.1^2)⁻¹+ω^2)*P z.1 t^2)):=by
    filter_upwards [(yx z.1 z.2).continuousAt.tendsto.eventually both] with t ht
    simp only [shellCurrents,ht.1,ht.2,mul_assoc]
  simp only [Function.comp_def] at a b
  rw [←a,←b,ta.deriv_eq,pb.deriv_eq,deriv_const_mul_field]
  exact shell_multiplier_divergence f ω z.1 z.2 reg ns eq

/-- On every compact nonpolar rectangle, the signed square integral of
the longitude derivative equals the four oriented boundary fluxes. Only
local C² and the homogeneous PDE on the rectangle are used. -/
theorem shell_rectangle_energy (f : ℝ → ℝ → ℝ) (ω : ℝ) (a b : ℝ × ℝ) (le : a≤b)
    (reg : ∀ z∈Icc a b,ContDiffAt ℝ 2 (Function.uncurry f) z)
    (ns : ∀ z∈Icc a b,Real.sin z.1≠0) (eq : ∀ z∈Icc a b,shellOperator ω f z.1 z.2=0) :
    let J:=shellCurrents f ω
    (∫ z in Icc a b,5*ω*Real.sin z.1*(deriv (f z.1) z.2)^2)=
      (((∫ s in a.1..b.1,(J (s,b.2)).2)-∫ s in a.1..b.1,(J (s,a.2)).2)+
        ∫ t in a.2..b.2,(J (b.1,t)).1)-∫ t in a.2..b.2,(J (a.1,t)).1 := by
  intro J
  let A:=fun z=>(J z).1;let B:=fun z=>(J z).2
  let E:=fun z : ℝ × ℝ=>5*ω*Real.sin z.1*(deriv (f z.1) z.2)^2
  have dj (z) (h : z∈Icc a b):=shell_currents_diff f ω z (reg z h) (ns z h)
  have point (z) (h : z∈Icc a b) : fderiv ℝ A z (1,0)+fderiv ℝ B z (0,1)=E z:=
    shell_current_divergence f ω z (reg z h) (ns z h) (eq z h)
  have energy : ContinuousOn E (Icc a b):=by
    let G:=fun z=>fderiv ℝ (Function.uncurry f) z (0,1)
    have dG (z) (h : z∈Icc a b) : DifferentiableAt ℝ G z:=
      ((reg z h).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl |>.clm_apply (differentiableAt_const _)
    have gc : ContinuousOn G (Icc a b):=fun z h=>(dG z h).continuousAt.continuousWithinAt
    have continuous : ContinuousOn (fun z : ℝ × ℝ=>5*ω*Real.sin z.1*(G z)^2) (Icc a b):=
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).continuousOn.mul (gc.pow 2)
    apply continuous.congr
    intro z h
    have d : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) z) z:=((reg z h).differentiableAt (by decide)).hasFDerivAt
    have curve : HasDerivAt (fun t=>(z.1,t)) (0,1) z.2:=(hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have d2:=d.comp_hasDerivAt z.2 curve
    have val : deriv (f z.1) z.2=G z:=by simpa [G,Function.comp_def] using d2.deriv
    simp only [E,val]
  have incl (z : ℝ × ℝ) (h : z∈Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ (∅ : Set (ℝ × ℝ))) : z∈Icc a b:=
    ⟨⟨h.1.1.1.le,h.1.2.1.le⟩,⟨h.1.1.2.le,h.1.2.2.le⟩⟩
  rw [show (∫ z in Icc a b,E z)=∫ z in Icc a b,fderiv ℝ A z (1,0)+fderiv ℝ B z (0,1) from
    setIntegral_congr_fun measurableSet_Icc (fun z h=>(point z h).symm)]
  exact integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le A B _ _ a b le ∅ countable_empty
    (fun z h=>(dj z h).fst.continuousAt.continuousWithinAt) (fun z h=>(dj z h).snd.continuousAt.continuousWithinAt)
    (fun z h=>(dj z (incl z h)).fst.hasFDerivAt) (fun z h=>(dj z (incl z h)).snd.hasFDerivAt)
    ((energy.congr point).integrableOn_compact isCompact_Icc)
end
end Ericksen.Plane.Dilation
