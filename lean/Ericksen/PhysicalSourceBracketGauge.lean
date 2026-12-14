import Ericksen.PolarSelectionLift

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On the developed physical source, read the intrinsic bracket from the reciprocal
spectrum in its spatial ruler. Every chosen inverse frame has its spatial mark at the
original source point. The bracket norm is continuous although the frames need not be. -/
theorem developed_source_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S) :
    ∃ h : V→BasedFrame (fun i=>(d i)⁻¹),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧
      (h x).point=tubeLogPosition x ∧ inverseCoord (h x).chart=placed (g.frame x).chart) ∧
      Continuous (fun x=>‖brackets (h x).state‖) ∧
      ∀ x,‖brackets (h x).state‖=intrinsicBracketNorm (fun i=>(d i)⁻¹)
        (inverseStrain (placed (g.frame x).chart)) (tubeLogPosition x) := by
  have di : Function.Injective (fun i=>(d i)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  choose h ch using fun x=>basedFrame_of_chart _ (reciprocal_equilibrium (g.frame x) pos) _ di (reciprocal_spectral_germ (g.frame x) pos)
  have prop (x) : (h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x ∧
      inverseCoord (h x).chart=placed (g.frame x).chart:=by
    refine ⟨ch x,?_,by rw [ch];rfl⟩
    change placed (h x).chart (h x).chart.base.coords=_
    rw [ch];exact ((reciprocal_mark_volume _ (g.frame x).inc.1).1).trans (g.mark x)
  have atChart (x y : V) (germ : placed (g.frame y).chart =ᶠ[𝓝 (tubeLogPosition y)] placed (g.frame x).chart) :
      intrinsicBracketNorm (fun i=>(d i)⁻¹) (inverseStrain (placed (g.frame x).chart)) (tubeLogPosition y)=‖brackets (h y).state‖ ∧
      ContinuousAt (intrinsicBracketNorm (fun i=>(d i)⁻¹) (inverseStrain (placed (g.frame x).chart))) (tubeLogPosition y):=by
    have eq : inverseCoord (h y).chart =ᶠ[𝓝 (h y).point] placed (g.frame x).chart:=by rw [(prop y).2.1,(prop y).2.2];exact germ
    simpa only [(prop y).2.1] using (actual_intrinsic_bracket di (h y) eq).2
  refine ⟨h,prop,continuous_iff_continuousAt.mpr ?_,fun x=>(atChart x x EventuallyEq.rfl).1.symm⟩
  intro x
  apply ((atChart x x EventuallyEq.rfl).2.comp (f:=tubeLogPosition) tube_log_position_smooth.continuous.continuousAt).congr
  filter_upwards [g.coherent x] with y eq
  exact (atChart x y eq).1

/-- A violating sequence on a fixed positive polar slab produces genuine reciprocal
frames centered on physical quarter-balls and exhausting bracket zooms of those balls.
Both small scales and the normalized bound refer to the source-ruler brackets. -/
theorem physical_polar_bracket_selection {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S) :
    ∃ h : V→BasedFrame (fun i=>(d i)⁻¹),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) ∧
    ∀ (u t s : ℕ→ℝ), (∀ n,0<u n ∧ u n≤1) →
      (∀ n,0<‖brackets (h ![Real.log (u n),t n,s n]).state‖) →
      Tendsto (fun n=>‖brackets (h ![Real.log (u n),t n,s n]).state‖*(u n/4)) atTop atTop →
      let o:=fun n=>cyl (u n) (t n) (s n)
      let B:=fun n y=>‖brackets (h (polarBallLabel (t n) y)).state‖
      ∃ z : ℕ→V,(∀ n,z n∈ball (o n) (u n/4) ∧ (h (polarBallLabel (t n) (z n))).point=z n) ∧
        let β:=fun n=>B n (z n);let ρ:=fun n=>u n/4-dist (z n) (o n)
        (∀ n,0<β n ∧ 0<ρ n ∧ B n (o n)*(u n/4)≤β n*ρ n) ∧
        Tendsto β atTop atTop ∧ Tendsto (fun n=>(β n)⁻¹) atTop (𝓝 0) ∧ Tendsto (fun n=>β n*ρ n/2) atTop atTop ∧
        (∀ n,zoomBracketReading (B n) (z n) 0=1) ∧
        ∀ R : ℝ,∀ᶠ n in atTop,∀ v∈closedBall (0:V) R,
          z n+(β n)⁻¹ • v∈ball (o n) (u n/4) ∧ zoomBracketReading (B n) (z n) v≤2 := by
  obtain ⟨h,hh,ct,_⟩:=developed_source_brackets pos inj g
  refine ⟨h,fun x=>⟨(hh x).1,(hh x).2.1⟩,?_⟩
  intro u t s pu po high o B
  have eq (n) : B n (o n)=‖brackets (h ![Real.log (u n),t n,s n]).state‖:=by
    dsimp only [B,o];rw [(polar_quarter_ball_lift _ _ _ (pu n).1).1]
  have cont (n) : ContinuousOn (B n) (closedBall (o n) (u n/4)):=fun x hx=>
    (ct.continuousAt.comp (f:=polarBallLabel (t n)) ((polar_quarter_ball_lift _ _ _ (pu n).1).2 x hx).1).continuousWithinAt
  obtain ⟨z,hz,prop,exh,base,_,bounds⟩:=exhausting_bracket_balls B o (fun n=>u n/4) (fun n=>div_pos (pu n).1 (by norm_num))
    (fun n=>eq n ▸ po n) cont (by simpa only [eq] using high)
  have small:=bracket_scale_vanishes _ _ (fun n=>(prop n).1.le) zero_lt_one (fun n=>by
    change u n/4-dist (z n) (o n)≤1;linarith [(pu n).2,dist_nonneg (x:=z n) (y:=o n)]) exh
  exact ⟨z,fun n=>⟨hz n,((hh _).2.1).trans (((polar_quarter_ball_lift _ _ _ (pu n).1).2 _ (ball_subset_closedBall (hz n))).2)⟩,prop,small.1,small.2,exh,base,bounds⟩

end
end Ericksen.Plane.Dilation
