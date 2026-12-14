import Ericksen.EmbeddedOrbitArea

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

/-- A compact everywhere-independent radial–axial surface is impossible.
The charts are actual local linear coordinate projections, with
differentiable inverse parametrizations. Their area, the chart
Jacobians and the finite cover are all constructed in the proof. -/
theorem no_compact_radial_surface (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty) (compact : IsCompact K)
    (e : K → PartialHomeomorph K OrbitPlane) (mark : ∀ x, x ∈ (e x).source)
    (L : K → (AugmentedIndex → ℝ) →L[ℝ] OrbitPlane)
    (projection : ∀ a y, y ∈ (e a).source → e a y = L a y.val)
    (inverseReg : ∀ a u, u ∈ (e a).target → DifferentiableAt ℝ (orbitParam (e a)) u)
    (R Z : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (hr : ContDiff ℝ 1 R) (hz : Differentiable ℝ Z)
    (ind : ∀ y : K, LinearIndependent ℝ ![R y.val,Z y.val])
    (curves : ∀ (y : K) (i : Fin 2), ∃ γ : ℝ → K, γ 0 = y ∧
      HasDerivAt (fun s => (γ s).val) (![R y.val,Z y.val] i) 0)
    (P : ℝ × (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (b : ℝ) (hb : 0 < b)
    (T : K ≃ₜ K) (timeMap : ∀ y : K, (T y).val = P (b,y.val))
    (reg : ∀ (y : K) t, t ∈ Icc 0 b → ContDiffAt ℝ 2 P (t,y.val))
    (ode : ∀ (y : K) t, t ∈ Icc 0 b → ∀ᶠ z in 𝓝 y.val, HasDerivAt (fun s => P (s,z)) (R (P (t,z))) t)
    (base : ∀ y : K, (fun z => P (0,z)) =ᶠ[𝓝 y.val] id)
    (bracket : ∀ (y : K) t, t ∈ Icc 0 b →
      fderiv ℝ Z (P (t,y.val)) (R (P (t,y.val))) - fderiv ℝ R (P (t,y.val)) (Z (P (t,y.val))) = Z (P (t,y.val))) :
    False := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : Nonempty K := ne.to_subtype
  let F := fun a => orbitParam (e a)
  let DF := fun a => fderiv ℝ (F a)
  let A := fun a u => orbitFrameColumns (L a (R (F a u))) (L a (Z (F a u)))
  have cont (a) : ContinuousOn (A a) (e a).target := by
    have fc : ContinuousOn (F a) (e a).target := continuous_subtype_val.comp_continuousOn (e a).continuousOn_symm
    exact orbit_frame_continuous _ _ _ (((L a).continuous.comp hr.continuous).comp_continuousOn fc)
      (((L a).continuous.comp hz.continuous).comp_continuousOn fc)
  have read (a y) (hy : y ∈ (e a).source) : F a (e a y) = y.val := congrArg Subtype.val ((e a).left_inv hy)
  have frame (a y) (hy : y ∈ (e a).source) (i : Fin 2) :
      DF a (e a y) (A a (e a y) (chartBasis i)) = ![R y.val,Z y.val] i := by
    obtain ⟨γ,start,vel⟩ := curves y i
    have recov := projection_chart_velocity (e a) (L a) (projection a) y hy _ (inverseReg a _ ((e a).map_source hy)).hasFDerivAt
      _ γ start vel
    dsimp only [A]
    rw [orbit_frame_basis,read a y hy]
    fin_cases i <;> simpa [DF,F] using recov
  have nonsing (a u) (hu : u ∈ (e a).target) : (A a u).det ≠ 0 := by
    let y := (e a).symm u
    have hy : y ∈ (e a).source := (e a).map_target hu
    have inv : e a y = u := (e a).right_inv hu
    apply projected_frame_nonsingular (L a) (DF a u) _ _ (ind y)
    · simpa [A,orbit_frame_basis,inv,F,orbitParam,y] using frame a y hy 0
    · simpa [A,orbit_frame_basis,inv,F,orbitParam,y] using frame a y hy 1
  let f := fun a c => orbitChartChange (e a) (e c) T
  let D := fun a c => fderiv ℝ (f a c)
  have trans (a c y) (hy : y ∈ (e a).source) (ht : T y ∈ (e c).source) :
      HasFDerivAt (f a c) (D a c (e a y)) (e a y) := by
    have dp := flow_space_hasFDerivAt P b y.val ((reg y b ⟨hb.le,le_rfl⟩).differentiableAt (by norm_num))
    rw [←read a y hy] at dp
    have h := (L c).hasFDerivAt.comp _ (dp.comp _ (inverseReg a _ ((e a).map_source hy)).hasFDerivAt)
    exact (h.congr_of_eventuallyEq (projection_chart_overlap (e a) (e c) _ (projection c) T _ timeMap y hy ht).1).differentiableAt.hasFDerivAt
  apply compact_atlas_area_obstruction e mark T A cont nonsing D b hb trans
  intro a c y hy ht
  let u := e a y
  have targetMark : f a c u = e c (T y) := by simp [u,f,orbitChartChange,(e a).left_inv hy]
  have targetIn : f a c u ∈ (e c).target := targetMark ▸ (e c).map_source ht
  have x0 : F a u = y.val := read a y hy
  have x1 : F c (f a c u) = (T y).val := targetMark ▸ read c _ ht
  rw [←targetMark]
  apply radial_chart_density P R Z (F a) (F c) (f a c) u b hb.le hr hz
    (x0 ▸ reg y) (x0 ▸ ode y) (x0 ▸ base y) (x0 ▸ bracket y) (DF a u) (DF c (f a c u)) (D a c u)
    (A a u) (A c (f a c u)) (inverseReg a u ((e a).map_source hy)).hasFDerivAt
    (inverseReg c _ targetIn).hasFDerivAt (trans a c y hy ht)
    (projection_chart_overlap (e a) (e c) _ (projection c) T _ timeMap y hy ht).2
    (projection_chart_derivative_injective (e c) (L c) (projection c) _ targetIn _ (inverseReg c _ targetIn).hasFDerivAt)
    (nonsing a u ((e a).map_source hy)) (nonsing c _ targetIn)
  · rw [x0]; exact frame a y hy
  · rw [x1,targetMark]; exact frame c (T y) ht

end
end Ericksen.Plane
