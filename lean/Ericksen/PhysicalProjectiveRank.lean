import Ericksen.WeightedProjectiveSlice

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Meridian Cartesian Compatibility
open scoped ContDiff

/-- The determining columns are the genuine derivative of the measured
Cartesian state evaluated on arbitrary principal-frame coefficients. -/
theorem physical_state_columns {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (v : V) :
    fderiv ℝ (chartMeridianState f) f.point (∑ i,v i • eigenFrame d f.axes i f.point)=killingColumns d f.state v := by
  obtain ⟨_,mark,_,_,h⟩ := f.system pos inj
  have reg := (h.state_smooth mark).differentiableAt (by simp)
  ext j
  rw [map_sum,Finset.sum_apply]
  change _=motionColumns d f.state (Fin.snoc v 0) j
  simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero,map_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (v i * ·)
  have di := hasFDerivAt_pi'.mp reg.hasFDerivAt j
  exact (DFunLike.congr_fun di.fderiv.symm _).trans (h.follows_circuit _ mark i j)

/-- The real range of the actual state differential equals the full
determining-column range, independently of the rank at the base. -/
theorem physical_state_range {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    LinearMap.range (fderiv ℝ (chartMeridianState f) f.point).toLinearMap=LinearMap.range (killingColumns d f.state) := by
  obtain ⟨_,mark,sub,spec,_⟩ := f.system pos inj
  have gram := (chart_grams f.chart d pos f.axes (sub mark) (spec _ mark).1 (spec _ mark).2).1
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    let c := rulerCoords d (fun i => eigenFrame d f.axes i f.point) v
    refine ⟨c,?_⟩
    have eq := physical_state_columns f pos inj c
    rw [ruler_expansion d _ gram (fun i => (pos i).ne') v] at eq
    exact eq.symm
  · rintro ⟨v,rfl⟩
    exact ⟨_,physical_state_columns f pos inj v⟩

/-- A linear map that kills exactly the Euler line preserves the rank of
every determining range transverse to Euler. -/
theorem transverse_linear_rank {A : V →ₗ[ℝ] Vec 17} {D : Vec 17 →ₗ[ℝ] Vec 17} {E : Vec 17}
    (ker : LinearMap.ker D=Submodule.span ℝ {E}) (transverse : E∉LinearMap.range A) :
    Module.finrank ℝ (LinearMap.range (D.comp A))=Module.finrank ℝ (LinearMap.range A) := by
  have dis := Submodule.disjoint_span_singleton_of_not_mem transverse
  have eq : LinearMap.ker (D.comp A)=LinearMap.ker A := by
    ext x
    change D (A x)=0 ↔ A x=0
    constructor
    · intro hx
      have mem : A x∈LinearMap.ker D := hx
      rw [ker] at mem
      exact Submodule.disjoint_def.mp dis _ (show A x∈LinearMap.range A from ⟨x,rfl⟩) mem
    · intro hx; rw [hx,map_zero]
  have r := (D.comp A).finrank_range_add_finrank_ker
  rw [eq,←A.finrank_range_add_finrank_ker] at r
  exact Nat.add_right_cancel r

/-- For every nonvanishing signed pivot the derivative of the normalized
physical state has the original determining rank whenever Euler is transverse. -/
theorem physical_projective_rank {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (transverse : euler f.state∉LinearMap.range (killingColumns d f.state)) (j : Fin 17) (nz : f.state j≠0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (projectiveSlice j ∘ chartMeridianState f) f.point).toLinearMap)=
      Module.finrank ℝ (LinearMap.range (killingColumns d f.state)) := by
  obtain ⟨_,mark,_,_,h⟩ := f.system pos inj
  have sm : ContDiffAt ℝ ∞ (chartMeridianState f) f.point := h.state_smooth mark
  have val : chartMeridianState f f.point=f.state := rfl
  have outer : DifferentiableAt ℝ (projectiveSlice j) (chartMeridianState f f.point) := (projective_slice_smooth j _ nz).differentiableAt (by simp)
  rw [fderiv_comp f.point outer (sm.differentiableAt (by simp))]
  change Module.finrank ℝ (LinearMap.range ((fderiv ℝ (projectiveSlice j) f.state).toLinearMap.comp _))=_
  have range := physical_state_range f pos inj
  rw [←range] at transverse ⊢
  exact transverse_linear_rank (projective_slice_kernel j _ nz) transverse

/-- At the original mark of a twisting off-axis pure pair the normalized
state map on Cartesian target space has rank two in every available slice. -/
theorem twisting_projective_rank_at_mark {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (twist : ∃ i,principalTwist f.axes i f.point≠0) (j : Fin 17) (nz : f.state j≠0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (projectiveSlice j ∘ chartMeridianState f) f.point).toLinearMap)=2 := by
  obtain ⟨transverse,rank,_⟩ := twisting_pure_pair_state_ranks f pos inj s t ns nt ps pt off push slope twist
  exact (physical_projective_rank f pos inj transverse j nz).trans rank

end
end Ericksen.Plane
