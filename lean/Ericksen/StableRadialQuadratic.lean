import Ericksen.QuadraticChartEstimate

namespace Ericksen.Plane.CylinderModes
noncomputable section
variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "EndR" => E →L[ℝ] E
local notation "Bil" => E →L[ℝ] E →L[ℝ] E

/-- Precompose the two inputs independently and apply a linear map on the output. -/
def chartBilinear (K : F →L[ℝ] G) (H : E →L[ℝ] E →L[ℝ] F) (a b : D →L[ℝ] E) :
    D →L[ℝ] D →L[ℝ] G :=
  ((ContinuousLinearMap.compL ℝ D F G K).comp
    (((H.precompR D).flip b).comp a))

@[simp] theorem chartBilinear_apply (K : F →L[ℝ] G) (H : E →L[ℝ] E →L[ℝ] F)
    (a b : D →L[ℝ] E) (v w : D) : chartBilinear K H a b v w=K (H (a v) (b w)) := rfl

def stableCorrection (A : EndR) (H : Bil) (x y : D →L[ℝ] E) :=
  chartBilinear (radialResolvent A (-2)) H x x + chartBilinear (radialResolvent A (-3)) H x y +
    chartBilinear (radialResolvent A (-3)) H y x + chartBilinear (radialResolvent A (-4)) H y y

theorem stableCorrection_homological (A : EndR) (split : radialSplit A) (H : Bil)
    (x y : D →L[ℝ] E) (L : D →L[ℝ] D) (v : D)
    (hx : x (L v)=(-1:ℝ) • x v) (hy : y (L v)=(-2:ℝ) • y v) :
    let P := stableCorrection A H x y
    fastPart A (H (x v) (x v))+P v (L v)+P (L v) v=A (P v v)+H (x v+y v) (x v+y v) := by
  intro P
  have f := radial_resolvent_fast A split (H (x v) (x v))
  have s := radial_resolvent_solves A split (k:=-3) (by norm_num) (by norm_num) (by norm_num) (H (x v) (y v))
  have t := radial_resolvent_solves A split (k:=-3) (by norm_num) (by norm_num) (by norm_num) (H (y v) (x v))
  have g := radial_resolvent_solves A split (k:=-4) (by norm_num) (by norm_num) (by norm_num) (H (y v) (y v))
  simp only [P,stableCorrection,ContinuousLinearMap.add_apply,chartBilinear_apply,hx,hy,map_smul,
    ContinuousLinearMap.smul_apply,map_add]
  linear_combination (norm := module) f+s+t+g

-- Use precisely the kernels occurring in the archived stable-chart statement.
abbrev slowSpace (A : EndR) := LinearMap.ker (A.toLinearMap+LinearMap.id)
abbrev fastSpace (A : EndR) := LinearMap.ker (A.toLinearMap+(2:ℝ) • LinearMap.id)
abbrev stableDomain (A : EndR) := slowSpace A × fastSpace A
def slowInput (A : EndR) := (slowSpace A).subtypeL.comp (ContinuousLinearMap.fst ℝ (slowSpace A) (fastSpace A))
def fastInput (A : EndR) := (fastSpace A).subtypeL.comp (ContinuousLinearMap.snd ℝ (slowSpace A) (fastSpace A))
def stableLinearRate (A : EndR) : stableDomain A →L[ℝ] stableDomain A :=
  ((-1:ℝ) • ContinuousLinearMap.fst ℝ _ _).prod ((-2:ℝ) • ContinuousLinearMap.snd ℝ _ _)

theorem stable_input_rates (A : EndR) (v : stableDomain A) :
    A (slowInput A v)=(-1:ℝ) • slowInput A v ∧ A (fastInput A v)=(-2:ℝ) • fastInput A v := by
  have x := v.1.property; change A v.1.val+v.1.val=0 at x
  have y := v.2.property; change A v.2.val+(2:ℝ) • v.2.val=0 at y
  change A v.1.val=(-1:ℝ) • v.1.val ∧ A v.2.val=(-2:ℝ) • v.2.val
  constructor
  · linear_combination (norm := module) x
  · linear_combination (norm := module) y

/-- The fast output projection with codomain the actual fast subspace. -/
def fastRange (A : EndR) (split : radialSplit A) : E →L[ℝ] fastSpace A :=
  (fastPart A).codRestrict _ fun u => by
    change A (fastPart A u)+(2:ℝ) • fastPart A u=0
    rw [(radial_parts_resolve A split u).2.1]; module

def stableResonance (A : EndR) (split : radialSplit A) (H : Bil) :=
  chartBilinear (fastRange A split) H (slowSpace A).subtypeL (slowSpace A).subtypeL

def stableQuadraticRate (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) :=
  chartBilinear (ContinuousLinearMap.inr ℝ (slowSpace A) (fastSpace A)) Q
    (ContinuousLinearMap.fst ℝ (slowSpace A) (fastSpace A)) (ContinuousLinearMap.fst ℝ _ _)

def stableJetChart (A : EndR) (H : Bil) :=
  jetChart (slowInput A+fastInput A) (stableCorrection A H (slowInput A) (fastInput A))

theorem stableJetChart_at_origin (A : EndR) (H : Bil) : AnalyticAt ℝ (stableJetChart A H) 0 ∧
    stableJetChart A H 0=0 ∧ ∀ v : stableDomain A,fderiv ℝ (stableJetChart A H) 0 v=v.1.val+v.2.val := by
  refine ⟨jetChart_analytic _ _ _,by simp [stableJetChart,jetChart],?_⟩
  intro v
  simp only [stableJetChart,jetChart_derivative,map_zero,ContinuousLinearMap.zero_apply,add_zero]
  rfl

theorem stableJetChart_cubic (A : EndR) (split : radialSplit A) (R : E → E) (H : Bil)
    (h : jetOrder (fun u => R u-(A u+H u u)) 3) :
    jetOrder (fun v : stableDomain A => fderiv ℝ (stableJetChart A H) v
      (-v.1,(-2:ℝ) • v.2+stableResonance A split H v.1 v.1)-R (stableJetChart A H v)) 3 := by
  let J := slowInput A+fastInput A
  let P := stableCorrection A H (slowInput A) (fastInput A)
  let Q := stableResonance A split H
  let L := stableLinearRate A
  let N := stableQuadraticRate A Q
  have linear (v : stableDomain A) : J (L v)=A (J v) := by
    obtain ⟨x,y⟩ := stable_input_rates A v
    change (-1:ℝ) • slowInput A v+(-2:ℝ) • fastInput A v=A (slowInput A v+fastInput A v)
    rw [map_add,x,y]
  have quadratic (v : stableDomain A) : J (N v v)+P v (L v)+P (L v) v=A (P v v)+H (J v) (J v) := by
    have eq := stableCorrection_homological A split H (slowInput A) (fastInput A) L v rfl rfl
    change ((0:E)+fastPart A (H v.1.val v.1.val))+_+_=_
    simpa only [zero_add] using eq
  have eq := quadratic_chart_defect R A H J P L N h linear quadratic
  apply eq.congr_left
  intro v
  have rate : L v+N v v=(-v.1,(-2:ℝ) • v.2+Q v.1 v.1) := by
    apply Prod.ext
    · change (-1:ℝ) • v.1+0 = -v.1; simp
    · rfl
  rw [rate]; rfl

end
end Ericksen.Plane.CylinderModes
