import Ericksen.NormalLeafSpacing
import Ericksen.UniaxialLevelFunction
namespace Ericksen.Repeated
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.Dilation Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- The projector pressure of a C³ director has the C³ regularity required for its normal flow. -/
theorem normal_pressure_C3 {n : V → V} {p : V → ℝ} {x : V} (reg : ContDiffAt ℝ 3 n x)
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p x) : ContDiffAt ℝ 3 p x := by
  have first := (pressure_iff_primitive _ _ _).mp bal
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨_,⟨_,first,fun _ h=>h⟩,?_⟩
  apply ContDiffAt.sum; intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  apply ContDiffAt.sum; intro j _
  have e := (contDiffAt_pi.mp reg i).mul (contDiffAt_pi.mp reg j)
  exact (e.fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const

/-- From the C.1 data obtain a C⁴ leaf label and a C³ normal velocity along
which that label increases at unit speed throughout a neighborhood. -/
theorem regular_normal_flow_data {n F : V → V} {p : V → ℝ} {x : V} {t : ℝ} (pos : 0<t) (distinct : t≠1)
    (sn : ContDiffAt ℝ 3 n x) (sf : ContDiffAt ℝ 3 F x)
    (g : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p x) :
    ∃ u : V → ℝ, ContDiffAt ℝ 4 u x ∧ ContDiffAt ℝ 3 (fun y=>Real.exp (-p y) • n y) x ∧
      ∀ᶠ y in 𝓝 x,HasFDerivAt u (pressureLeafForm n p y) y ∧
        fderiv ℝ u y (Real.exp (-p y) • n y)=1 := by
  obtain ⟨u,lab⟩:=uniaxial_leaf_label pos distinct sn sf g bal
  have sp:=normal_pressure_C3 sn bal
  have du:=lab.mono fun _ h=>h.2.1
  have form : ContDiffAt ℝ 3 (pressureLeafForm n p) x := by
    change ContDiffAt ℝ 3 (fun y=>∑ i : Fin 3,(Real.exp (p y) • n y) i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x
    apply ContDiffAt.sum;intro i _
    exact (contDiffAt_pi.mp (sp.exp.smul sn) i).smul contDiffAt_const
  refine ⟨u,contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,du,fun _ k=>k⟩,form⟩,sp.neg.exp.smul sn,?_⟩
  filter_upwards [lab] with y h
  exact ⟨h.2.1,by rw [map_smul,h.2.2.1,smul_eq_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero]⟩

/-- A parametrized clock flow with the leaf label as coordinate zero supplies
orthogonality and the lapse without independent horizontal metric hypotheses. -/
theorem normal_chart_from_clock {X n : V → V} {p u : V → ℝ} {z : V} {a : ℝ}
    (dx : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ X y)
    (label : ∀ᶠ y in 𝓝 z, HasFDerivAt u (pressureLeafForm n p (X y)) (X y) ∧ dot (n (X y)) (n (X y))=1)
    (flow : ∀ᶠ y in 𝓝 z,pd 0 X y=Real.exp (-p (X y)) • n (X y))
    (clock : u ∘ X =ᶠ[𝓝 z] fun y=>a+y 0) :
    normalChart X (n ∘ X) (fun y=>Real.exp (-p (X y))) z := by
  filter_upwards [dx,label,flow,clock.eventuallyEq_nhds] with y d h f c
  refine ⟨Real.exp_pos _,h.2,f,?_⟩
  intro i hi
  have e:=pd_congr c i
  have constant : HasFDerivAt (fun y : V=>a+y 0) (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 0) y :=
    (hasFDerivAt_apply (𝕜:=ℝ) 0 y).const_add a
  unfold pd at e
  rw [(h.1.comp y d.hasFDerivAt).fderiv,constant.fderiv,ContinuousLinearMap.comp_apply,pressureLeafForm,axisForm_apply] at e
  have right : basisVector i 0=0:=by simp [basisVector,hi,Ne.symm hi]
  change dotProduct (_ • _) _=basisVector i 0 at e
  rw [right,smul_dotProduct,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Real.exp_ne_zero _)

end
end Ericksen.Repeated
