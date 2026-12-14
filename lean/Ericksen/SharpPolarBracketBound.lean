import Ericksen.PhysicalPolarZoomGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On a developed physically realized tube of positive simple spectrum with
matched centered similarities, one source frame gauge works for both polar rays.
On each compact interior axial slab the product of radius and bracket norm
is bounded uniformly at every real longitude. -/
theorem developed_sharp_polar_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ s,(S s).base=materialShellMark c.sourceCenter U 1 s ∧ materialRealizedGerm d c (S s)) :
    ∃ h : V→BasedFrame (fun i=>(d i)⁻¹),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧
      (h x).point=tubeLogPosition x) ∧ ∀ l H : ℝ,0<l → l≤H → ∃ C>0,∀ u t s : ℝ,
      0<u → u≤min 1 l → |s|∈Icc l H → u*‖brackets (h ![Real.log u,t,s]).state‖≤C := by
  obtain ⟨h,hh,sel⟩:=physical_polar_bracket_selection pos inj g
  refine ⟨h,hh,?_⟩
  intro l H pl ord
  obtain ⟨K,cp,away,band⟩:=polar_quarter_compact_band l H pl ord
  let A : Set V:={w | 0<w 0 ∧ w 0≤min 1 l ∧ |w 2|∈Icc l H}
  let F:=fun w : V=>‖brackets (h ![Real.log (w 0),w 1,w 2]).state‖
  suffices bounded : ∃ C : ℝ,∀ w∈A,w 0*F w≤C by
    obtain ⟨C,bd⟩:=bounded
    exact ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun u t s pu hu hs=>
      (bd ![u,t,s] ⟨pu,hu,hs⟩).trans (le_max_right ..)⟩
  by_contra bad
  obtain ⟨w,hw,large⟩:=bracket_violating_sequence A (fun w=>w 0) F (fun _ hw=>hw.1) bad
  let u:=fun n=>w n 0
  let t:=fun n=>w n 1
  let s:=fun n=>w n 2
  have ax (n) : 0<u n ∧ u n≤min 1 l ∧ |s n|∈Icc l H:=(hw n).1
  obtain ⟨z,hz,pz,high,_,_,_,windows⟩:=sel u t s (fun n=>⟨(ax n).1,(ax n).2.1.trans (min_le_left ..)⟩) (fun n=>(hw n).2) large
  let f:=fun n=>h (polarBallLabel (t n) (z n))
  let D:=polarRulerGenerator c.material U
  have cen : D.field 0=0:=by
    have e:=polar_ruler_generator_field c.material U ort 0
    rw [mulVec_zero,←sc,c.source_zero] at e
    have v:=congrArg U.transpose.mulVec e
    simpa [mulVec_mulVec,ort,sc,D] using v
  have actual (n) : ∀ᶠ y in 𝓝 (f n).chart.base.coords,fderiv ℝ (placed (f n).chart) y (c.spatial.field y)=D.field (placed (f n).chart y):=by
    dsimp only [f]
    rw [(hh _).1]
    exact inverse_proper_match _ _ _ (developed_frame_match g sc cd ort det spin phys _)
  let T:=fun n v=>polarBallStrain g (t n) (z n+(f n).scale • v)
  have invc (v : V) : inverseCoord (h v).chart=placed (g.frame v).chart:=by rw [(hh v).1];rfl
  apply no_exhausting_polar_zoom (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) f c.spatial D 0 cen K cp away
    (fun n=>by rw [sub_zero,show (f n).point=z n from (hz n).2];exact band _ _ _ (ax n).1 (ax n).2.1 (ax n).2.2 (ball_subset_closedBall (hz n).1))
    (fun n=>norm_pos_iff.mp (pz n).1) high actual T 2 (by norm_num)
  · intro n
    have ag:=polar_rescaled_strain_germ g (u n) (t n) (s n) (ax n).1 (z n) 0 (f n).scale (by simpa using (hz n).1)
    change T n =ᶠ[_] _
    rw [show (f n).point=z n from (hz n).2,show inverseCoord (f n).chart=_ from invc _]
    simpa only [T,zero_add,smul_zero,add_zero] using ag
  · intro R
    filter_upwards [windows R] with n wn v hv
    obtain ⟨inside,bd⟩:=wn v (ball_subset_closedBall hv)
    let y:=z n+(f n).scale • v
    let a:=polarBallLabel (t n) y
    have mark : (h a).point=y:=((hh _).2).trans (((polar_quarter_ball_lift _ _ _ (ax n).1).2 _ (ball_subset_closedBall inside)).2)
    refine ⟨h a,?_,?_⟩
    · rw [show (f n).scale=‖brackets (f n).state‖⁻¹ from rfl,inv_mul_eq_div]
      exact bd
    · rw [mark,invc]
      exact polar_rescaled_strain_germ g _ _ _ (ax n).1 (z n) v (f n).scale inside

end
end Ericksen.Plane.Dilation
