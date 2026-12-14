import Ericksen.SharpPolarBracketBound

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Every ordered derivative of a rescaled physical ruler is controlled at its mark
by one constant for the fixed spectrum, the word, and the scaled bracket bound.
This covers marks with a zero bracket as well. -/
theorem bounded_physical_ruler_word {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (M : ℝ) (pm : 0≤M) (w : List (Fin 3)) :
    ∃ L : ℝ,∀ (f : BasedFrame d) (δ : ℝ),0<δ → δ*‖brackets f.state‖≤M →
      ‖cartesianWord w (chartReading f.chart d f.axes δ f.point) 0‖≤L := by
  have ct : Continuous (rulerWord d w):=continuous_iff_continuousAt.mpr (fun x=>(rulerWord_analytic d w x trivial).continuousAt)
  obtain ⟨L,b⟩:=((compact_boundedBasedData d (isolated_both_rulers pos inj).1 pm).image ct.norm).bddAbove
  refine ⟨L,?_⟩
  intro f δ pd bd
  obtain ⟨mem,law,_⟩:=rescaled_frame_observation pos inj f δ M pd bd
  rw [(cartesianWord_germ law w).self_of_nhds]
  exact b ⟨_,mem,rfl⟩

/-- At bounded pole-distance scale the normalized initial states have one
subsequence on which every fixed ordered derivative converges at the mark.
A positive lower bracket bound survives in the limiting state. -/
theorem pole_distance_base_jets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : ℕ→BasedFrame d) (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) (m M : ℝ)
    (bd : ∀ n,δ n*‖brackets (f n).state‖∈Icc m M) :
    let S:=fun n=>chartReading (f n).chart d (f n).axes (δ n) (f n).point
    ∃ b∈boundedBasedData d M,∃ φ : ℕ→ℕ,StrictMono φ ∧ m≤‖brackets b.1‖ ∧
      ∀ w,Tendsto (fun n=>cartesianWord w (S (φ n)) 0) atTop (𝓝 (rulerWord d w b)) := by
  intro S
  have data:=fun n=>rescaled_frame_observation pos inj (f n) (δ n) M (pd n) (bd n).2
  have pm:=(mul_nonneg (pd 0).le (norm_nonneg _)).trans (bd 0).2
  obtain ⟨b,hb,φ,mono,lim⟩:=(compact_boundedBasedData d (isolated_both_rulers pos inj).1 pm).tendsto_subseq (x:=fun n=>S n 0) (fun n=>(data n).1)
  refine ⟨b,hb,φ,mono,?_,?_⟩
  · have ct : Continuous (fun x : RulerData=>‖brackets x.1‖):=by unfold brackets; fun_prop
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (ct.continuousAt.tendsto.comp lim)
    intro n
    have eq : (S (φ n) 0).1=dilation (δ (φ n)) (f (φ n)).state:=by simp [S,chartReading,BasedFrame.state]
    change m≤‖brackets (S (φ n) 0).1‖
    simpa only [eq,(block_dilation ..).1,norm_smul,Real.norm_of_nonneg (pd _).le] using (show m≤δ (φ n)*‖brackets (f (φ n)).state‖ from (bd _).1)
  · intro w
    exact (((rulerWord_analytic d w _ trivial).continuousAt.tendsto.comp lim)).congr fun n=>
      ((cartesianWord_germ (data _).2.1 w).self_of_nhds).symm

end
end Ericksen.Plane.Dilation
