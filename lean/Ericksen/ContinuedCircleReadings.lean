import Ericksen.IntrinsicBracketNorm
import Ericksen.TranslatedCircleCollars

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Frame Phase

/-- The intrinsic reciprocal computed using the value and first derivative of
a common inverse development in the original physical coordinates. -/
def developedReciprocal (H : V → V) (s t : Generator 0) (y : V) : ℝ :=
  let b (i : Fin 3) := orbitTime t y (basisVector i)-orbitTime s (H y) (fderiv ℝ H y (basisVector i))
  (Real.sqrt (dot (t.field y) (t.field y)*dot b b))⁻¹

/-- An actual inverse germ and a common inverse development give identical
reciprocal germs, including at points where the amplitude is zero. -/
theorem developed_reciprocal_germ (c : Chart) (s t : Generator 0) {H : V → V} {y : V}
    (agree : inverseCoord c =ᶠ[𝓝 y] H) :
    intrinsicReciprocal c s t =ᶠ[𝓝 y] developedReciprocal H s t := by
  filter_upwards [agree,agree.fderiv (𝕜:=ℝ)] with z hz der
  simp only [intrinsicReciprocal,developedReciprocal,hz,der]

/-- Realized frames with a common inverse along a periodic meridian supply the
physical circle readings. Neither a periodic choice of signs nor a bound on
brackets is required. The actual frames witnessing the readings lie on this curve. -/
theorem readings_of_realized_meridian {d} (inj : Function.Injective d) (c : CircleGeometry)
    (H : V → V) (γ : ℝ → V) {T : ℝ} (pT : 0<T) (ct : Continuous γ) (period : Function.Periodic γ T)
    (frames : ∀ x,∃ h : BasedFrame d,h.point=γ x ∧ c.Realized h ∧ inverseCoord h.chart =ᶠ[𝓝 (γ x)] H)
    (mer : ∀ x,∃ θ : ℝ,(fun u => γ (x+u)) =ᶠ[𝓝 0]
      markedMeridianCircle c.target c.axisPoint (γ x) c.radius θ) :
    ∃ a : CircleReadings d c,a.period=T ∧ ∀ x,∃ h : BasedFrame d,h.point=γ x ∧
      c.Realized h ∧ inverseCoord h.chart =ᶠ[𝓝 (γ x)] H ∧ ‖brackets h.state‖=a.bracket x := by
  let B := intrinsicBracketNorm d (inverseStrain H)
  let R := developedReciprocal H c.source c.target
  have read (x) (h : BasedFrame d) (atX : h.point=γ x) (agree : inverseCoord h.chart =ᶠ[𝓝 (γ x)] H) :
      B (γ x)=‖brackets h.state‖ ∧ ContinuousAt B (γ x) := by
    rw [←atX] at agree ⊢; exact (actual_intrinsic_bracket inj h agree).2
  have cb : Continuous (B ∘ γ) := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨h,atX,_,agree⟩ := frames x
    exact (read x h atX agree).2.comp ct.continuousAt
  let a : CircleReadings d c := {
    bracket := B ∘ γ, reciprocal := R ∘ γ, period := T, positive := pT
    repeatReadings := fun x => by simp only [Function.comp_apply,period x]
    continuousBracket := cb
    measured := fun x => by
      obtain ⟨h,atX,real,agree⟩ := frames x
      obtain ⟨θ,arc⟩ := mer x
      refine ⟨h,real,θ,(read x h atX agree).1,?_⟩
      have cv : Tendsto (fun u => γ (x+u)) (𝓝 0) (𝓝 (γ x)) := by
        simpa using (ct.comp (continuous_const.add continuous_id)).continuousAt (x := (0:ℝ)) |>.tendsto (f := fun u => γ (x+u))
      have eq := cv.eventually (developed_reciprocal_germ h.chart c.source c.target agree)
      filter_upwards [eq,arc] with u he ha
      change R (γ (x+u))=intrinsicReciprocal h.chart c.source c.target (markedMeridianCircle c.target c.axisPoint h.point c.radius θ u)
      rw [atX,←ha]; exact he.symm }
  refine ⟨a,rfl,?_⟩; intro x
  obtain ⟨h,atX,real,agree⟩ := frames x
  exact ⟨h,atX,real,agree,(read x h atX agree).1.symm⟩

end
end Ericksen.Plane
