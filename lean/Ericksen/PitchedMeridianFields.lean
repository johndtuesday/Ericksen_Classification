import Ericksen.PitchedMeridianRadius

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- The signed physical pitch coordinates, in the same source length unit as
the seventeen coframe readings and three orbit-velocity coordinates. -/
def screwPitchPair (s t : Generator 0) : P := ![screwSignedPitch s,screwSignedPitch t]

/-- The actual 22-coordinate state, including both signed pitches divided by
the measured source radius. The 20 older coordinates retain the full velocity. -/
def screwStateMark {d : V} (f : BasedFrame d) (s t : Generator 0) (r : ℝ) :
    AugmentedIndex ⊕ Fin 2 → ℝ := Sum.elim (normMark f t r) (fun i=>screwPitchPair s t i/r)

/-- The radial and axial ambient vector fields on all 22 coordinates. Their
old slots use the full generator, including its component along the axis. -/
def screwStateField (d : V) (G : ℝ) (b : Fin 2) (x : AugmentedIndex ⊕ Fin 2 → ℝ) :
    AugmentedIndex ⊕ Fin 2 → ℝ := Sum.elim (stateField d G b (fun i=>x (.inl i)))
      (fun i=>if b=0 then -x (.inr i) else 0)

/-- Both ambient fields are analytic, including where a pitch vanishes. -/
theorem screw_state_field_analytic (d : V) (G : ℝ) (b : Fin 2) (x) :
    AnalyticAt ℝ (screwStateField d G b) x := by
  have proj : AnalyticAt ℝ (fun z : AugmentedIndex ⊕ Fin 2 → ℝ=>fun i : AugmentedIndex=>z (.inl i)) x :=
    AnalyticAt.pi fun i=>(ContinuousLinearMap.proj (Sum.inl i : AugmentedIndex ⊕ Fin 2) : (AugmentedIndex ⊕ Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt _
  apply AnalyticAt.pi; intro i; cases i with
  | inl j =>
    exact ((ContinuousLinearMap.proj j : (AugmentedIndex → ℝ) →L[ℝ] ℝ).analyticAt _).comp ((state_field_analytic d G b _).comp proj)
  | inr j =>
    by_cases e : b=0
    · simpa only [screwStateField,Sum.elim_inr,if_pos e] using
        ((ContinuousLinearMap.proj (Sum.inr j : AugmentedIndex ⊕ Fin 2) : (_ → ℝ) →L[ℝ] ℝ).analyticAt x).neg
    · simpa only [screwStateField,Sum.elim_inr,if_neg e] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : AugmentedIndex ⊕ Fin 2 → ℝ=>(0:ℝ)) x)

/-- Attaching two inverse-radius coordinates preserves local C² regularity
and intertwines both scaled physical derivatives with the enlarged fields. -/
theorem screw_extend_meridian_jets (d : V) (G : ℝ) (p : P) (X : P → AugmentedIndex → ℝ)
    {y : P} (py : 0<y 0) (sm : ContDiffAt ℝ 2 X y)
    (law : ∀ b,fderiv ℝ X y (meridianInputField b y)=stateField d G b (X y)) :
    let Y := fun q : P=>Sum.elim (X q) (fun i=>p i/q 0)
    ContDiffAt ℝ 2 Y y ∧ ∀ b,fderiv ℝ Y y (meridianInputField b y)=screwStateField d G b (Y y) := by
  intro Y
  let pr := (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)
  have ds (i : Fin 2) : HasFDerivAt (fun q : P=>p i/q 0) _ y :=
    ((hasDerivAt_const (y 0) (p i)).div (hasDerivAt_id' (y 0)) py.ne').comp_hasFDerivAt y pr.hasFDerivAt
  have smooth : ContDiffAt ℝ 2 Y y := by
    apply contDiffAt_pi.mpr; intro i; cases i with
    | inl j => exact contDiffAt_pi.mp sm j
    | inr j => exact contDiffAt_const.div pr.contDiff.contDiffAt py.ne'
  refine ⟨smooth,fun b=>?_⟩
  ext k
  have component := (hasFDerivAt_pi'.mp (smooth.differentiableAt (by decide)).hasFDerivAt k).fderiv
  cases k with
  | inl j =>
    have dx := (hasFDerivAt_pi'.mp (sm.differentiableAt (by decide)).hasFDerivAt j).fderiv
    exact (DFunLike.congr_fun component (meridianInputField b y)).symm.trans
      ((DFunLike.congr_fun dx (meridianInputField b y)).trans (congrFun (law b) j))
  | inr j =>
    refine (DFunLike.congr_fun component (meridianInputField b y)).symm.trans ?_
    change fderiv ℝ (fun q : P=>p j/q 0) y (meridianInputField b y)=_
    rw [(ds j).fderiv]
    fin_cases b <;> simp [screwStateField,Y,pr,meridianInputField,Pi.basisFun_apply,smul_eq_mul] <;>
      field_simp [py.ne'] <;> ring

end
end Ericksen.Plane.CylinderModes
