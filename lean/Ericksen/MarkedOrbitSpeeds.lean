import Ericksen.MarkedMeridianState

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The three normalized velocity entries carry the target metric weights. -/
def targetSpeedReading (d : V) (r : ℝ) (x : AugmentedIndex → ℝ) :=
  r^2*∑ i : Fin 3,d i*(x (.inr i))^2

/-- Parseval's identity in a signed, orthogonal ruler with squared lengths d. -/
theorem weighted_ruler_speed (d : V) (b : Fin 3 → V) (gramB : gram b d)
    (units : ∀ i,d i≠0) (v : V) : dot v v=∑ i,d i*(rulerCoords d b v i)^2 := by
  calc
    dot v v = dotProduct (∑ i,rulerCoords d b v i • b i) v := by rw [ruler_expansion d b gramB units v]; rfl
    _ = ∑ i,rulerCoords d b v i * dotProduct (b i) v := by simp [Fin.sum_univ_three,add_dotProduct,smul_dotProduct]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dotProduct_comm (b i) v]
      unfold rulerCoords dotProduct
      field_simp [units i]; ring

/-- The physical target speed on the original placed slice is a radius-and-state
observable; the factor r² cancels the normalization of the three velocity entries. -/
theorem marked_target_speed {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    (speedSq t ∘ placedMeridianSlice f s y) =ᶠ[𝓝 y]
      fun q => targetSpeedReading d (q 0) (markedMeridianState f s t y q) := by
  obtain ⟨U,here,sub,spec,sys⟩ := f.system pos inj
  have ct : Tendsto (placedMeridianSlice f s y) (𝓝 y) (𝓝 f.point) :=
    placed_meridian_slice_mark f s y ▸ (placed_meridian_slice_smooth f s y).continuousAt.tendsto
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  filter_upwards [ct.eventually (sys.op.mem_nhds here),pr] with q hq hr
  let z := placedMeridianSlice f s y q
  have gr := (chart_grams f.chart d pos f.axes (sub hq) (spec _ hq).1 (spec _ hq).2).1
  change dot (t.field z) (t.field z)=(q 0)^2*∑ i,d i*(chartMeridianVelocity f t z i/q 0)^2
  rw [weighted_ruler_speed d _ gr (fun i => (pos i).ne'),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change d i*(chartMeridianVelocity f t z i)^2=_
  field_simp [hr.ne']

theorem marked_source_speed {d : V} (f : BasedFrame d) (s : Generator 0) (y : P)
    (hy : 0<y 0) (spin : s.spin≠0) (pure : dot s.spin s.translation=0)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) (q : P) :
    speedSq s (sourceMeridianSlice f s y q)=(q 0)^2*dot s.spin s.spin := by
  have ns : dot s.spin s.spin≠0 := fun h => spin (dotProduct_self_eq_zero.mp h)
  unfold speedSq dot at radius ⊢
  change dotProduct (s.field _) (s.field _) = (q 0)^2*dotProduct s.spin s.spin
  rw [slice_pure_velocity f s y q hy.ne' ns pure,smul_dotProduct,dotProduct_smul]
  change (q 0/y 0)*((q 0/y 0)*speedSq s f.chart.base.coords)=_
  rw [show speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin from radius]
  field_simp [hy.ne']; change q 0*(q 0*((y 0)^2*dot s.spin s.spin))=(q 0)^2*dot s.spin s.spin*(y 0*y 0); ring

/-- Changing an observable away from its germ preserves axial independence. -/
theorem axialIndependentAt_congr {E : Type*} {f g : P → E} {y : P} (eq : f =ᶠ[𝓝 y] g)
    (h : axialIndependentAt g y) : axialIndependentAt f y := by
  have ct : Continuous (fun q : P => (![q 0,y 1] : P)) := continuous_pi fun i => by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have base : (![y 0,y 1] : P)=y := by ext i; fin_cases i <;> rfl
  filter_upwards [eq,h,(ct.tendsto' _ _ base).eventually eq] with q hq same hk
  exact hq.trans (same.trans hk.symm)

theorem marked_target_speed_independent {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (fixed : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0) :
    axialIndependentAt (speedSq t ∘ placedMeridianSlice f s y) y :=
  axialIndependentAt_congr (marked_target_speed f s t y hy pos inj)
    (axialIndependentAt_read (marked_axial_independence f s t y hy pos inj spin push fixed) (targetSpeedReading d))

/-- At positive radius the squared source speed has a single-valued inverse
radius. The target speed factors locally through the measured source speed. -/
theorem actual_speed_factorization {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (pure : dot s.spin s.translation=0)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) (push : forwardMatch f s t)
    (fixed : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0) :
    ∃ φ : ℝ → ℝ,∀ᶠ q in 𝓝 y,speedSq t (placedMeridianSlice f s y q)=φ (speedSq s (sourceMeridianSlice f s y q)) := by
  have ns : dot s.spin s.spin≠0 := fun h => spin (dotProduct_self_eq_zero.mp h)
  refine ⟨fun u => speedSq t (placedMeridianSlice f s y ![Real.sqrt (u/dot s.spin s.spin),y 1]),?_⟩
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  filter_upwards [marked_target_speed_independent f s t y hy pos inj spin push fixed,pr] with q h hr
  simpa only [marked_source_speed f s y hy spin pure radius,mul_div_cancel_right₀ _ ns,Real.sqrt_sq hr.le] using h

end
end Ericksen.Plane.CylinderModes
