import Ericksen.PositiveRulerDevelopment

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- If one chart reads a smooth moving basis as constant, its forward and
inverse maps are smooth throughout a common open germ. -/
theorem chart_smooth_from_basis {e : PartialHomeomorph V V} {E : Fin 3→V→V} {z : V}
    (mem : z∈e.source) (de : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ (e : V→V) y)
    (reg : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (E i) y)
    (live : ∀ᶠ y in 𝓝 z,(movingFrameMatrix E y).det≠0)
    (read : ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ (e : V→V) y (E i y)=basisVector i) :
    ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ (e : V→V) y ∧ ContDiffAt ℝ ∞ (e.symm : V→V) (e y) := by
  have law : ∀ᶠ y in 𝓝 z,HasFDerivAt (e : V→V) (frameSynthesis E y).inverse y := by
    filter_upwards [de,live,read] with y d l h
    apply d.hasFDerivAt.congr_fderiv
    apply frame_reading_ext l
    intro i;rw [h];symm
    exact (frame_synthesis_invertible l).inverse_apply_eq.mpr (frame_synthesis_column E y i).symm
  filter_upwards [reg,live,eventually_eventually_nhds.mpr law,e.open_source.mem_nhds mem] with y s l der src
  have smooth : ContDiffAt ℝ ∞ (e : V→V) y := by
    apply contDiffAt_pi.mpr
    intro i
    apply primitive_smooth_at_mark (frame_dual_regular s l i)
    exact der.mono fun x h=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) i).hasFDerivAt.comp x h
  obtain ⟨D,eq⟩:=frame_synthesis_invertible l
  have f : HasFDerivAt (e : V→V) (D.symm : V→L[ℝ]V) y := by
    simpa only [←eq,ContinuousLinearMap.inverse_equiv] using der.self_of_nhds
  have back:=e.left_inv src
  exact ⟨smooth,e.contDiffAt_symm (e.map_source src) (f₀':=D.symm) (back.symm ▸ f) (back.symm ▸ smooth)⟩

/-- Under the manuscript's smoothness on a neighborhood there is one pair
of open source and image sets on which forward and inverse are both C∞.
The same development measures the ruler on every pair of tangent vectors there. -/
theorem open_flat_metric_development {A : V→ParallelCoefficient} {g : V→V→L[ℝ](V→L[ℝ]ℝ)} {z : V}
    (s : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ A y) (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y)
    (tors : ∀ᶠ y in 𝓝 z,∀ u v,A y u v=A y v u)
    (metric : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ g y ∧ parallelMetricAt A g y)
    (pos : (rulerGram (g z)).PosDef) :
    ∃ (e : PartialHomeomorph V V) (U : Set V),IsOpen U ∧ z∈U ∧ U⊆e.source ∧ e z=0 ∧
      IsOpen (e '' U) ∧ ContDiffOn ℝ ∞ (e : V→V) U ∧ ContDiffOn ℝ ∞ (e.symm : V→V) (e '' U) ∧
      ∀ y∈U,∀ u v,g y u v=dot (fderiv ℝ (e : V→V) y u) (fderiv ℝ (e : V→V) y v) := by
  obtain ⟨b,basis,orth⟩:=positive_ruler_basis (g z) pos
  obtain ⟨E,e,mem,zero,se,_,law,read,isom⟩:=parallel_development_witness s.self_of_nhds flat tors metric basis orth
  have reg : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (E i) y := by
    filter_upwards [s,eventually_eventually_nhds.mpr law] with y sY data
    exact fun i=>smooth_of_parallel_equation sY (data.mono fun _ d=>d.2 i)
  have both:=chart_smooth_from_basis mem (((contDiffAt_infty.mp se 1).eventually (by decide)).mono
    fun _ d=>d.differentiableAt le_rfl) reg (law.mono fun _ h=>h.1) read
  obtain ⟨U,includeU,op,here⟩:=mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 z,y∈e.source from e.open_source.mem_nhds mem).and (both.and isom))
  have src : U⊆e.source:=fun _ hy=>(includeU hy).1
  refine ⟨e,U,op,here,src,zero,e.isOpen_image_of_subset_source op src,
    fun y hy=>(includeU hy).2.1.1.contDiffWithinAt,?_,fun y hy=>(includeU hy).2.2⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (includeU hy).2.1.2.contDiffWithinAt

end
end Ericksen.Variable
