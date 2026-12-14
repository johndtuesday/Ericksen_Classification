import Ericksen.PolarRulerProjectorWords

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- For actual Cartesian readings, undoing a zoom of radius r multiplies
an ordered physical derivative of length m by r to the power m. -/
theorem pole_projector_word_rescale {d : V} (f : BasedFrame d) (i a b : Fin 3)
    (r : ℝ) (w : List (Fin 3)) :
    let p:=f.chart.base.coords
    let T:=fun x=>materialProjectorStress d (placed f.chart) i x a b
    cartWord (fun j _=>basisVector j) (T ∘ undilate p r) w 0=
      r^w.length*cartWord (fun j _=>basisVector j) T w p := by
  intro p T
  have hd (x : V) : HasFDerivAt (undilate p r) (r • ContinuousLinearMap.id ℝ V) x:=by
    simpa only [undilate,zero_add] using (hasFDerivAt_const (𝕜:=ℝ) p x).add ((hasFDerivAt_id x).const_smul r)
  have patch : ∀ᶠ x in 𝓝 (0:V),DifferentiableAt ℝ (undilate p r) x ∧ ∀ j,
      fderiv ℝ (undilate p r) x (basisVector j)=r • basisVector j:=Eventually.of_forall fun x=>
    ⟨(hd x).differentiableAt,fun j=>by rw [(hd x).fderiv];rfl⟩
  have near : Tendsto (undilate p r) (𝓝 0) (𝓝 p):=by simpa [undilate] using (hd 0).continuousAt.tendsto
  have regular (v) : ∀ᶠ x in 𝓝 (0:V),DifferentiableAt ℝ (cartWord (fun j _=>basisVector j) T v) (undilate p r x):=by
    filter_upwards [near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with x hx
    exact (ruler_word_smooth (fun j=>basisVector j) (material_projector_smooth d f.chart i a b hx) v).differentiableAt (by simp)
  simpa only [undilate,smul_zero,add_zero] using
    (scaled_word_transport (fun j _=>basisVector j) (fun j _=>basisVector j) _ r patch T regular w).self_of_nhds

/-- On either signed physical tube, fixing an interior height slab and an
ordered derivative gives a bound for every projector entry times radius to
the order. This uses physical matching alone, whichever pole is selected. -/
theorem pole_tube_projector_words {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (l h : ℝ) (pl : 0<l) (ord : l≤h) (w : List (Fin 3)) (i a b : Fin 3) :
    ∃ K : ℝ,0≤K ∧ ∀ u θ z : ℝ,0<u → u≤min 1 l → |z|∈Icc l h →
      let y:V:=![Real.log u,θ,z]
      let f:=g.frame y
      let T:=fun x=>materialProjectorStress d (placed f.chart) i x a b
      u^w.length*|cartWord (fun j _=>basisVector j) T w (tubeLogPosition y)|≤K := by
  obtain ⟨k,hk,sharp⟩:=developed_sharp_polar_brackets pos inj g H.source H.target H.ort H.det H.spin H.physical
  obtain ⟨M,pM,bd⟩:=sharp l h pl ord
  obtain ⟨K,pK,cap⟩:=pole_bounded_projector_word pos inj pM.le w i a b
  refine ⟨K,pK,?_⟩;intro u θ z pu thin hz y f T
  have est:=cap f (k y) (hk y).1 u pu (bd u θ z pu thin hz)
  have point : (k y).point=f.chart.base.coords:=(hk y).2.trans (g.mark _).symm
  rw [point] at est
  change |cartWord _ (T ∘ undilate f.chart.base.coords u) w 0|≤K at est
  rw [pole_projector_word_rescale f i a b u w,abs_mul,abs_of_nonneg (pow_nonneg pu.le _)] at est
  simpa only [g.mark,f,T] using est

end
end Ericksen.Plane.Dilation
