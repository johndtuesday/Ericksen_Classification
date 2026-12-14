import Ericksen.CylinderMeridianRecenter

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- Material directors obtained by applying the inverse derivative to spatial principal columns. -/
def materialColumns {d : V} (f : BasedFrame d) (z : V) : Mat :=
  fun i => fderiv ℝ (inverseCoord f.chart) z (eigenFrame d f.axes i z)

/-- At the mark, the physical material columns in any unit of length are the same. -/
theorem columns_at_mark {d : V} (f : BasedFrame d) (r : ℝ) :
    (radiusRulers f r 0).2.2.1=materialColumns f f.point := by
  funext i; rw [radius_material_column]; simp [radiusRulers,chartReading,materialColumns]

/-- Continuity of the measured material ruler follows from smoothness of the inverse
deformation and of the signed principal frame. -/
theorem columns_continuous {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ContinuousAt (materialColumns f) f.point := by
  obtain ⟨U,mark,_,_,h⟩ := f.system pos inj
  have inv := f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))
  apply continuousAt_pi.mpr
  intro i
  exact ((inv.fderiv_right (m:=0) (by simp)).clm_apply ((h.he _ mark i).of_le (by simp))).continuousAt

/-- Orientation as the scalar triple product is continuous on the full space of rulers. -/
theorem ruler_volume_continuous : Continuous (fun A : Mat => signedRulerVolume A) := by
  unfold signedRulerVolume
  simp [dotProduct,Fin.sum_univ_three,crossProduct]
  fun_prop

/-- A continuous real reading whose square is one locally keeps its marked sign. -/
theorem sign_germ {X : Type*} [TopologicalSpace X] {x : X} {s : X → ℝ}
    (ct : ContinuousAt s x) (unit : ∀ᶠ z in 𝓝 x,(s z)^2=1) : s =ᶠ[𝓝 x] fun _ => s x := by
  have base := unit.self_of_nhds
  have nz : s x+s x≠0 := by intro eq; nlinarith
  filter_upwards [unit,(ct.add continuousAt_const).eventually_ne nz] with z hz nonzero
  have prod : (s z-s x)*(s z+s x)=0 := by linear_combination hz-base
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nonzero)

/-- Along the local physical family the rebased ruler has precisely the original
orientation throughout a neighborhood, even when the arbitrary family is discontinuous outside it. -/
theorem orientation_of_rebases {d : V} (f : BasedFrame d) (g : P → BasedFrame d) (s : Generator 0)
    (y : P) (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (reb : ∀ᶠ q in 𝓝 y, ∃ hx : sourceMeridianSlice f s y q∈f.chart.source,
      (g q).chart=f.chart.rebase (sourceMeridianSlice f s y q) hx ∧ (g q).axes=f.axes) :
    ∀ᶠ q in 𝓝 y,signedRulerVolume (radiusRulers (g q) (q 0) 0).2.2.1=
      signedRulerVolume (radiusRulers f (y 0) 0).2.2.1 := by
  let X := placedMeridianSlice f s y
  let σ := fun q => signedRulerVolume (materialColumns f (X q))
  have mark : X y=f.point := placed_meridian_slice_mark .. 
  have ct : ContinuousAt σ y := ruler_volume_continuous.continuousAt.comp
    ((mark.symm ▸ columns_continuous f pos inj).comp (placed_meridian_slice_smooth f s y).continuousAt)
  have agree : ∀ᶠ q in 𝓝 y,(radiusRulers (g q) (q 0) 0).2.2.1=materialColumns f (X q) := by
    filter_upwards [reb] with q data
    obtain ⟨hx,eq,axes⟩ := data
    rw [columns_at_mark]; unfold materialColumns BasedFrame.point
    rw [eq,axes]; rfl
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have unit : ∀ᶠ q in 𝓝 y,(σ q)^2=1 := by
    filter_upwards [agree,positive] with q eq hq
    change (signedRulerVolume (materialColumns f (X q)))^2=1
    rw [←eq]
    exact signed_ruler_volume_sq _ (radius_ruler_mark (g q) hq pos inj).2.1.2.2.1
  filter_upwards [agree,sign_germ ct unit] with q eq sign
  rw [eq,columns_at_mark]; exact sign.trans (congrArg (fun z => signedRulerVolume (materialColumns f z)) mark)

end
end Ericksen.Plane.CylinderModes
