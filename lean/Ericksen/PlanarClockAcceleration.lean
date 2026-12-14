import Ericksen.PlanarLeafClock
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The transverse tangent velocity and the first differentiated plane
equation in the normalized clock. The two leaf labels may be oblique. -/
theorem planar_clock_first_jet {X N : V→V} {L : V→ℝ} {y : V}
    (sx : ContDiffAt ℝ 2 X y) (dn : DifferentiableAt ℝ N y) (dl : DifferentiableAt ℝ L y)
    (chart : normalChart X N L y) (i : Fin 3) (hi : i≠0) (flat : pd i N y=0) :
    pd 0 (pd i X) y=pd i L y • N y ∧ dot (pd 0 N y) (pd i X y)= -pd i L y := by
  have e : pd 0 X =ᶠ[𝓝 y] fun z=>L z • N z:=chart.mono fun _ h=>h.2.2.1
  have mix : pd 0 (pd i X) y=pd i L y • N y:=by
    rw [normal_pd_commute sx,pd_congr e,normal_pd_smul dl dn,flat,smul_zero,add_zero]
  have ort : (fun z=>dot (N z) (pd i X z)) =ᶠ[𝓝 y] fun _=>0:=chart.mono fun _ h=>h.2.2.2 i hi
  have d:=pd_congr ort 0
  rw [normal_pd_dot dn ((normal_pd_regular (k:=1) sx i).differentiableAt (by decide)),mix] at d
  change _+dotProduct (N y) (_ • _) = _ at d
  rw [dotProduct_smul,show dotProduct (N y) (N y)=1 from chart.self_of_nhds.2.1] at d
  simp [pd,smul_eq_mul] at d
  exact ⟨mix,by unfold pd;linarith only [d]⟩

/-- On a rank-zero chart the second clock derivative of the unit director
is normal to both coordinate tangents, including at a stationary normal.
This is the moving-plane ODE in the zero-profile pressure gauge. -/
theorem planar_clock_acceleration {X N : V→V} {L : V→ℝ}
    (sx : ContDiffAt ℝ 2 X 0) (sn : ContDiffAt ℝ 2 N 0) (sl : ContDiffAt ℝ 2 L 0)
    (chart : normalChart X N L 0) (rank : ∀ᶠ y in 𝓝 (0:V),Function.Injective (fderiv ℝ X y))
    (rates : ∀ᶠ y in 𝓝 (0:V),(∀ i : Fin 3,i≠0 → pd i N y=0) ∧ pd 0 L y=0) :
    ∀ᶠ y in 𝓝 (0:V),pd 0 (pd 0 N) y=dot (pd 0 (pd 0 N) y) (N y) • N y := by
  have jets : ∀ᶠ y in 𝓝 (0:V),∀ i : Fin 3,i≠0 → pd 0 (pd i X) y=pd i L y • N y ∧ dot (pd 0 N y) (pd i X y)= -pd i L y:=by
    filter_upwards [sx.eventually (by decide),sn.eventually (by decide),sl.eventually (by decide),eventually_eventually_nhds.mpr chart,rates] with y x n l ch r i hi
    exact planar_clock_first_jet x (n.differentiableAt (by decide)) (l.differentiableAt (by decide)) ch i hi (r.1 i hi)
  filter_upwards [sx.eventually (by decide),sn.eventually (by decide),sl.eventually (by decide),eventually_eventually_nhds.mpr chart,rank,jets.eventually_nhds,rates.eventually_nhds] with y x n l ch inj j h
  have un : (fun z=>dot (N z) (N z)) =ᶠ[𝓝 y] fun _=>1:=ch.mono fun _ z=>z.2.1
  have orth:=pd_congr un 0
  rw [normal_pd_dot (n.differentiableAt (by decide)) (n.differentiableAt (by decide)),show dot (N y) (pd 0 N y)=dot (pd 0 N y) (N y) from dotProduct_comm ..] at orth
  rw [show pd 0 (fun _ : V=>(1:ℝ)) y=0 by simp [pd]] at orth
  have z : dot (pd 0 N y) (N y)=0:=by linarith only [orth]
  apply planar_annihilator ch inj
  intro i hi
  have first : (fun w=>dot (pd 0 N w) (pd i X w)) =ᶠ[𝓝 y] fun w=> -pd i L w:=j.mono fun _ a=>(a i hi).2
  have zero : pd i (pd 0 L) y=0:=(pd_congr (show pd 0 L =ᶠ[𝓝 y] fun _=>0 from h.mono fun _ a=>a.2) i).trans (by simp [pd])
  have D:=pd_congr first 0
  rw [normal_pd_dot ((normal_pd_regular (k:=1) n 0).differentiableAt (by decide)) ((normal_pd_regular (k:=1) x i).differentiableAt (by decide)),(j.self_of_nhds i hi).1] at D
  have neg : pd 0 (fun w=> -pd i L w) y= -pd 0 (pd i L) y:=DFunLike.congr_fun ((normal_pd_regular (k:=1) l i).differentiableAt (by decide)).hasFDerivAt.neg.fderiv _
  rw [neg,normal_pd_commute l 0 i,zero] at D
  change _+dotProduct (pd 0 N y) (_ • _)=_ at D
  simpa only [dotProduct_smul,show dotProduct (pd 0 N y) (N y)=0 from z,smul_zero,add_zero,neg_zero] using D

end
end Ericksen.Repeated
