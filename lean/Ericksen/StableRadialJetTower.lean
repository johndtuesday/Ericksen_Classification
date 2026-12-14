import Ericksen.HomogeneousChartRemainder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "EndR" => E →L[ℝ] E

def normalVelocity (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (v : stableDomain A) :=
  stableLinearRate A v+stableQuadraticRate A Q v v

theorem normalVelocity_formula (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (v : stableDomain A) :
    normalVelocity A Q v=(-v.1,(-2:ℝ) • v.2+Q v.1 v.1) := by
  apply Prod.ext
  · change (-1:ℝ) • v.1+0 = -v.1; simp
  · rfl

def normalDefect (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (R : E → E)
    (F : stableDomain A → E) (v : stableDomain A) := fderiv ℝ F v (normalVelocity A Q v)-R (F v)

theorem normalDefect_analytic (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) {R : E → E}
    (hr : AnalyticAt ℝ R 0) {F : stableDomain A → E} (hf : AnalyticAt ℝ F 0) (hz : F 0=0) :
    AnalyticAt ℝ (normalDefect A Q R F) 0 := by
  have hv : AnalyticAt ℝ (normalVelocity A Q) 0 := jetChart_analytic _ _ _
  have ar : AnalyticAt ℝ R (F 0) := hz ▸ hr
  exact (((ContinuousLinearMap.id ℝ (stableDomain A →L[ℝ] E)).analyticAt_bilinear _).comp
    (f:=fun v => (fderiv ℝ F v,normalVelocity A Q v)) (hf.fderiv.prod hv)).sub (ar.comp hf)

/-- If the invariance error vanishes to order n≥3, a single homogeneous correction
improves it to order n+1 without changing the chosen quadratic normal field. -/
theorem stable_radial_jet_step (A : EndR) (split : radialSplit A) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    {R : E → E} (hr : AnalyticAt ℝ R 0) (der : fderiv ℝ R 0=A) {F : stableDomain A → E}
    (hf : AnalyticAt ℝ F 0) (hz : F 0=0) {n : ℕ} (degree : 3≤n) (ord : jetOrder (normalDefect A Q R F) n) :
    ∃ P : stableDomain A [×n]→L[ℝ] E,
      jetOrder (normalDefect A Q R (fun v => F v+homogeneousValue P v)) (n+1) := by
  let B := normalDefect A Q R F
  obtain ⟨H,tail⟩ := analytic_leading_homogeneous (normalDefect_analytic A Q hr hf hz).neg ord.neg_left
  let P := stablePolynomialInverse A H
  let U := homogeneousValue P
  let L := stableLinearRate A
  let N := stableQuadraticRate A Q
  have solve (v) : fderiv ℝ U v (L v)-A (U v)=homogeneousValue H v :=
    stable_polynomial_homological A split degree H v
  have error : jetOrder (fun v => B v+homogeneousValue H v) (n+1) :=
    tail.neg_left.congr_left (by intro v; dsimp [B]; abel)
  have uz := (homogeneous_zero_jet (by omega : 2≤n) P).1
  have cf : Tendsto F (𝓝 0) (𝓝 0) := hz ▸ hf.continuousAt.tendsto
  have cu : Tendsto U (𝓝 0) (𝓝 0) := uz ▸ (homogeneous_analytic P 0).continuousAt.tendsto
  have fo : jetOrder F 1 := by
    simpa [jetOrder,hz] using hf.differentiableAt.isBigO_sub.norm_right
  have inc := analytic_increment_order hr fo (homogeneous_order P) (by omega : 1≤n) cf cu
  have extra := homogeneous_quadratic_velocity (by omega : 1≤n) P N
  refine ⟨P,((error.add extra).sub inc).congr' ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [hf.eventually_analyticAt] with v hv
  have hd := hv.differentiableAt.hasFDerivAt.add (homogeneous_analytic P v).differentiableAt.hasFDerivAt
  simp only [normalDefect,hd.fderiv,ContinuousLinearMap.add_apply,Pi.add_apply,Pi.sub_apply,B,der,normalVelocity,map_add]
  have h := solve v
  dsimp only [L,N,U] at *
  linear_combination (norm := abel) -h

/-- A compatible sequence of analytic polynomial charts: start with the physical quadratic chart,
then add precisely one homogeneous polynomial of degree j+3 at step j. Each has the same
quadratic velocity and the displayed order of invariance error. -/
theorem stable_radial_jet_tower (A : EndR) (split : radialSplit A) {R : E → E}
    (hr : AnalyticAt ℝ R 0) (der : fderiv ℝ R 0=A) (T : E →L[ℝ] E →L[ℝ] E)
    (taylor : jetOrder (fun u => R u-(A u+T u u)) 3) :
    let Q := stableResonance A split T
    ∃ F : ℕ → stableDomain A → E, F 0=stableJetChart A T ∧
      (∀ j, ∃ P : stableDomain A [×(j+3)]→L[ℝ] E, ∀ v,F (j+1) v=F j v+homogeneousValue P v) ∧
      ∀ j, AnalyticAt ℝ (F j) 0 ∧ F j 0=0 ∧
        (∀ v : stableDomain A, fderiv ℝ (F j) 0 v=v.1.val+v.2.val) ∧ jetOrder (normalDefect A Q R (F j)) (j+3) := by
  classical
  intro Q
  let Good := fun (j : ℕ) (F : stableDomain A → E) => AnalyticAt ℝ F 0 ∧ F 0=0 ∧
    (∀ v : stableDomain A, fderiv ℝ F 0 v=v.1.val+v.2.val) ∧ jetOrder (normalDefect A Q R F) (j+3)
  have start : Good 0 (stableJetChart A T) := by
    obtain ⟨a,b,c⟩ := stableJetChart_at_origin A T
    refine ⟨a,b,c,?_⟩
    change jetOrder (fun v => fderiv ℝ (stableJetChart A T) v (normalVelocity A Q v)-R (stableJetChart A T v)) 3
    simpa only [normalVelocity_formula,Q] using stableJetChart_cubic A split R T taylor
  let Step := fun (j : ℕ) (F G : stableDomain A → E) => ∃ P : stableDomain A [×(j+3)]→L[ℝ] E, ∀ v,G v=F v+homogeneousValue P v
  have next (j : ℕ) (F : {F // Good j F}) : ∃ G : {G // Good (j+1) G}, Step j F.val G.val := by
    obtain ⟨a,b,c,d⟩ := F.property
    obtain ⟨P,ord⟩ := stable_radial_jet_step A split Q hr der a b (by omega : 3≤j+3) d
    obtain ⟨pz,pd⟩ := homogeneous_zero_jet (by omega : 2≤j+3) P
    refine ⟨⟨_,a.add (homogeneous_analytic P 0),by simp [b,pz],?_,ord⟩,P,fun _ => rfl⟩
    intro v
    change fderiv ℝ (fun z => F.val z+homogeneousValue P z) 0 v=v.1.val+v.2.val
    rw [(a.differentiableAt.hasFDerivAt.add (homogeneous_analytic P 0).differentiableAt.hasFDerivAt).fderiv,pd,add_zero,c]
  let seq : (j : ℕ) → {F // Good j F} := Nat.rec ⟨_,start⟩ (fun j F => (next j F).choose)
  exact ⟨fun j => (seq j).val,rfl,fun j => (next j (seq j)).choose_spec,fun j => (seq j).property⟩
end
end Ericksen.Plane.CylinderModes
