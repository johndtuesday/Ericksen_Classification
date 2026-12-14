import Ericksen.ExteriorRadialClock
import Ericksen.StableChartCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

def exteriorFieldGerm (R : E → E) (z : ℝ → E) : Prop :=
  Tendsto z atTop (𝓝 0) ∧ ∀ᶠ r in atTop,HasDerivAt z (r⁻¹ • R (z r)) r

theorem exteriorFieldGerm_congr {R : E → E} {z w : ℝ → E} (eq : z =ᶠ[atTop] w)
    (h : exteriorFieldGerm R w) : exteriorFieldGerm R z := by
  refine ⟨h.1.congr' eq.symm,?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp eq
  filter_upwards [eventually_gt_atTop b,h.2] with r hr hd
  have near : z =ᶠ[𝓝 r] w := by filter_upwards [Ioi_mem_nhds hr] with x hx; exact hb x (le_of_lt hx)
  rw [hb r hr.le]
  exact hd.congr_of_eventuallyEq near

theorem exterior_amplitudes_injective (Q : X →L[ℝ] X →L[ℝ] Y) {r : ℝ} (hr : r≠0) :
    Function.Injective (fun p : X×Y => stableExteriorRay Q p.1 p.2 r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have first := congrArg (fun u : X×Y => r • u.1) h
  have ac : a=c := by simpa [stableExteriorRay,smul_smul,hr] using first
  subst c
  have second := congrArg (fun u : X×Y => (r^2) • u.2) h
  have bd : b=d := by simpa [stableExteriorRay,smul_smul,hr] using second
  exact Prod.ext rfl bd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A common inverse on the stable slice makes amplitudes unique from equality of ambient germs. -/
theorem exterior_chart_amplitudes_unique {F : X×Y → E} {q : E → X×Y}
    (left : ∀ᶠ u in 𝓝 0,q (F u)=u) (Q : X →L[ℝ] X →L[ℝ] Y) {p v : X×Y}
    (same : (fun r => F (stableExteriorRay Q p.1 p.2 r)) =ᶠ[atTop] (fun r => F (stableExteriorRay Q v.1 v.2 r))) :
    p=v := by
  have good := same.and (((stableExteriorRay_tendsto Q p.1 p.2).eventually left).and
    (((stableExteriorRay_tendsto Q v.1 v.2).eventually left).and (eventually_gt_atTop (0:ℝ))))
  obtain ⟨r,h,lp,lv,hr⟩ := good.exists
  apply exterior_amplitudes_injective Q hr.ne'
  exact lp.symm.trans ((congrArg q h).trans lv)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- One pair of amplitudes works at every radius above the specified cutoff. -/
theorem lifted_tail_amplitudes {F : X×Y → E} {z : ℝ → E} (Q : X →L[ℝ] X →L[ℝ] Y)
    {q : E → X×Y} {U : Set (X×Y)} {s : ℝ} (tail : ∀ r∈Ioi (Real.exp s),
      q (z r)∈U ∧ F (q (z r))=z r ∧ HasDerivAt (q ∘ z)
        (r⁻¹ • (-(q (z r)).1,(-2:ℝ) • (q (z r)).2+Q (q (z r)).1 (q (z r)).1)) r) :
    ∃ p : X×Y, ∀ r>Real.exp s,z r=F (stableExteriorRay Q p.1 p.2 r) := by
  let u := q ∘ z
  have laws r (hr : r∈Ioi (Real.exp s)) : stableRadiusLaws Q (fun t => (u t).1) (fun t => (u t).2) r := by
    have du := (tail r hr).2.2
    exact ⟨(ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt r du,
      (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt r du⟩
  obtain ⟨p,hp,_⟩ := stable_radius_representation Q isOpen_Ioi isPreconnected_Ioi
    (fun r hr => (Real.exp_pos s).trans hr) (show Real.exp s+1∈Ioi (Real.exp s) by exact lt_add_one (Real.exp s)) laws
  refine ⟨p,?_⟩
  intro r hr
  have he : u r=stableExteriorRay Q p.1 p.2 r := Prod.ext (hp r hr).1 (hp r hr).2
  exact (tail r hr).2.1.symm.trans (congrArg F he)

/-- One unique pair represents an entire approaching exterior free-field germ. -/
theorem trapped_exterior_amplitudes {F : X×Y → E} {R : E → E} (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1))) {z : ℝ → E}
    (h : exteriorFieldGerm R z) :
    ∃! p : X×Y, z =ᶠ[atTop] (fun r => F (stableExteriorRay Q p.1 p.2 r)) := by
  obtain ⟨q,s,left,tail⟩ := trapped_exterior_tail lift univ univ_mem h.1 h.2
  obtain ⟨p,hp⟩ := lifted_tail_amplitudes Q tail
  have rep : z =ᶠ[atTop] (fun r => F (stableExteriorRay Q p.1 p.2 r)) :=
    (eventually_gt_atTop (Real.exp s)).mono hp
  exact ⟨p,rep,fun v hv => exterior_chart_amplitudes_unique left Q (hv.symm.trans rep)⟩

theorem exterior_chart_classification [CompleteSpace E] {F : X×Y → E} {R : E → E}
    (Q : X →L[ℝ] X →L[ℝ] Y) (ana : AnalyticAt ℝ F 0) (mark : F 0=0)
    (eq : ∀ᶠ u in 𝓝 0,fderiv ℝ F u (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)=R (F u))
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1))) (z : ℝ → E) :
    exteriorFieldGerm R z ↔ ∃! p : X×Y, z =ᶠ[atTop] (fun r => F (stableExteriorRay Q p.1 p.2 r)) := by
  refine ⟨trapped_exterior_amplitudes Q lift,?_⟩
  rintro ⟨p,hp,_⟩
  exact exteriorFieldGerm_congr hp (analytic_exterior_rays Q ana mark eq p.1 p.2)
end
end Ericksen.Plane.CylinderModes
