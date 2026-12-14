import Ericksen.UnstableAnalyticParam
import Ericksen.InwardTransverseWeights

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinates ordered with the +1 variable on the invariant slice. -/
def unstableCoordinates (A : E →L[ℝ] E) (sp : radialSplit A) :
    (growingSpace A × stableDomain A) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (radialCoordinatesEquiv A sp)

/-- Straightening the +1 parametrization leaves an independent pair of transverse coordinates. -/
def extendedUnstableChart (A : E →L[ℝ] E) (H : growingSpace A → E)
    (u : growingSpace A × stableDomain A) := H u.1+(slowInput A+fastInput A) u.2

/-- On a pure transverse displacement the conjugated linearization acts with weights −1 and −2. -/
theorem unstable_transverse_linearization (A : E →L[ℝ] E) (sp : radialSplit A) (y : stableDomain A) :
    let L := unstableCoordinates A sp
    L.symm (A (L (0,y)))=(0,(-(y.1),(-2:ℝ) • y.2)) := by
  intro L
  apply L.injective
  rw [L.apply_symm_apply]
  change A (slowInput A y+fastInput A y+(0:E))=slowInput A _+fastInput A _+0
  obtain ⟨a,b⟩ := stable_input_rates A y
  simp only [add_zero,map_add,a,b]
  change (-1:ℝ) • y.1.val+(-2:ℝ) • y.2.val= -y.1.val+(-2:ℝ) • y.2.val
  simp

/-- At the origin, appending the transverse variables gives an invertible full derivative. -/
theorem unstable_coordinate_derivative (A : E →L[ℝ] E) (sp : radialSplit A) {H : growingSpace A → E}
    (an : AnalyticAt ℝ H 0) (tan : fderiv ℝ H 0=(growingSpace A).subtypeL) :
    HasStrictFDerivAt (extendedUnstableChart A H) (unstableCoordinates A sp).toContinuousLinearMap 0 := by
  let s := ContinuousLinearMap.fst ℝ (growingSpace A) (stableDomain A)
  let t := (slowInput A+fastInput A).comp (ContinuousLinearMap.snd ℝ (growingSpace A) (stableDomain A))
  have h := (an.hasStrictFDerivAt.comp (0:growingSpace A × stableDomain A) s.hasStrictFDerivAt).add t.hasStrictFDerivAt
  rw [tan] at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change u.1.val+(slowInput A u.2+fastInput A u.2)=(slowInput A u.2+fastInput A u.2)+u.1.val
  abel

/-- An invariant +1 slice and its two transverse linear weights give a relative
bound uniform right up to the slice, in its joint product norm. -/
theorem unstable_relative_error {S X Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : S×(X×Y) → S×(X×Y)} {B : (S×(X×Y)) →L[ℝ] S×(X×Y)}
    (der : HasStrictFDerivAt P B 0) (weights : ∀ y : X×Y,(B (0,y)).2=(-y.1,(-2:ℝ) • y.2))
    (slice : ∀ᶠ x in 𝓝 (0:S),(P (x,0)).2=0) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ u in 𝓝 (0:S×(X×Y)),‖(P u).2-(-u.2.1,(-2:ℝ) • u.2.2)‖≤ε*‖u.2‖ := by
  have pair : Tendsto (fun u : S×(X×Y) => (u,(u.1,(0:X×Y)))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.tendsto.prodMk_nhds (continuous_fst.continuousAt.prodMk continuousAt_const).tendsto
  filter_upwards [pair.eventually (der.snd.isLittleO.bound ep),continuous_fst.continuousAt.tendsto.eventually slice] with u h eq
  have dif : u-(u.1,0)=(0,u.2) := by ext <;> simp
  change ‖(P u).2-(P (u.1,0)).2-(B (u-(u.1,0))).2‖≤ε*‖u-(u.1,0)‖ at h
  have np : ‖((0:S),u.2)‖=‖u.2‖ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  simpa only [dif,weights,eq,sub_zero,np] using h

end
end Ericksen.Plane.CylinderModes
