import Ericksen.NullMaterialArea
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Metric Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The material area law and normalized velocities force the differential
equation preceding (N2), with the actual mixed Cartesian derivative. -/
theorem null_normalized_transport {w U Vz : V → ℝ} {d : ℝ → ℝ} {p : V}
    (aw : AnalyticAt ℝ w p) (ad : AnalyticAt ℝ d (p 0)) (pos : 0<p 1)
    (vel : ∀ᶠ y in 𝓝 p,U y=nullVelocityX w y+d (y 0) ∧ Vz y=nullVelocityZ w y)
    (area : ∀ᶠ y in 𝓝 p,y 1*(pd 1 U y+pd 2 Vz y)+U y=0) :
    ∀ᶠ y in 𝓝 p,2*y 1*pd 1 (pd 2 w) y+pd 2 w y= -d (y 0)/y 1 := by
  have t : ContinuousAt (fun y : V=>y 0) p := continuousAt_apply 0 p
  filter_upwards [eventually_eventually_nhds.mpr vel,aw.eventually_analyticAt,
    t.tendsto.eventually ad.eventually_analyticAt,area,(continuousAt_apply 1 p).eventually (lt_mem_nhds pos)]
    with y near a b eq plus
  have dx := pd_congr (near.mono fun _ h=>h.1) 1
  have dz := pd_congr (near.mono fun _ h=>h.2) 2
  have j := null_velocity_jets a
  have dt : AnalyticAt ℝ (fun z : V=>d (z 0)) y := b.comp (f:=fun z : V=>z 0)
    ((ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).analyticAt y)
  rw [(null_partial_rules j.1.differentiableAt dt.differentiableAt 1).1,
    null_time_horizontal b (by decide),add_zero,(j.2.2 1).1] at dx
  rw [(j.2.2 2).2,pd_commute a.contDiffAt 2 1] at dz
  rw [dx,dz,near.self_of_nhds.1] at eq
  simp [basisVector,nullVelocityX] at eq
  apply (eq_div_iff (ne_of_gt plus)).mpr
  linarith only [eq]

/-- Integration on a common positive rectangle fixes the two functions
in (N2) on anchor lines. Both profiles vary jointly analytically with time
and their spatial argument, and the height profile vanishes at the anchor. -/
theorem null_joint_transport_potential {w : V → ℝ} {d : ℝ → ℝ} {p : V}
    (aw : AnalyticAt ℝ w p) (ad : AnalyticAt ℝ d (p 0)) (pos : 0<p 1)
    (eq : ∀ᶠ y in 𝓝 p,2*y 1*pd 1 (pd 2 w) y+pd 2 w y= -d (y 0)/y 1) :
    ∃ F G : ℝ × ℝ → ℝ,AnalyticAt ℝ F (p 0,p 2) ∧ AnalyticAt ℝ G (p 0,p 1) ∧
      (∀ t,F (t,p 2)=0) ∧ ∀ᶠ y in 𝓝 p,
      w y=d (y 0)*y 2/y 1+F (y 0,y 2)/Real.sqrt (y 1)+G (y 0,y 1) := by
  let X (q : ℝ × ℝ) : V := ![q.1,p 1,q.2]
  let Z (q : ℝ × ℝ) : V := ![q.1,q.2,p 2]
  let T (q : ℝ × ℝ) : V := ![q.1,p 1,p 2]
  let F (q : ℝ × ℝ) := Real.sqrt (p 1)*(w (X q)-d q.1*q.2/(p 1)-(w (T q)-d q.1*p 2/(p 1)))
  let G (q : ℝ × ℝ) := w (Z q)-d q.1*p 2/q.2
  have same : (![p 0,p 1,p 2] : V)=p := by funext i;fin_cases i <;> rfl
  have eX : X (p 0,p 2)=p := same
  have eZ : Z (p 0,p 1)=p := same
  have eT : T (p 0,p 2)=p := same
  have aX (q) : AnalyticAt ℝ X q := by apply analyticAt_pi_iff.mpr;intro i;fin_cases i <;>
    first | exact analyticAt_fst | exact analyticAt_snd | exact analyticAt_const
  have aZ (q) : AnalyticAt ℝ Z q := by apply analyticAt_pi_iff.mpr;intro i;fin_cases i <;>
    first | exact analyticAt_fst | exact analyticAt_snd | exact analyticAt_const
  have aT (q) : AnalyticAt ℝ T q := by apply analyticAt_pi_iff.mpr;intro i;fin_cases i <;>
    first | exact analyticAt_fst | exact analyticAt_snd | exact analyticAt_const
  have D (s : ℝ) : AnalyticAt ℝ (fun q : ℝ × ℝ=>d q.1) (p 0,s) := ad.comp (f:=Prod.fst) analyticAt_fst
  have fx := (show AnalyticAt ℝ w (X (p 0,p 2)) by rw [eX];exact aw).comp (aX _)
  have fz := (show AnalyticAt ℝ w (Z (p 0,p 1)) by rw [eZ];exact aw).comp (aZ _)
  have ft := (show AnalyticAt ℝ w (T (p 0,p 2)) by rw [eT];exact aw).comp (aT _)
  refine ⟨F,G,analyticAt_const.mul ((fx.sub (((D _).mul analyticAt_snd).div analyticAt_const pos.ne')).sub
    (ft.sub (((D _).mul analyticAt_const).div analyticAt_const pos.ne'))),
    fz.sub (((D _).mul analyticAt_const).div analyticAt_snd pos.ne'),fun t=>by simp [F,X,T],?_⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (eq.and aw.eventually_analyticAt)
  let s := min r (p 1)/2
  have hs : 0<s := half_pos (lt_min hr pos)
  have sr : s<r := by dsimp only [s];linarith [min_le_left r (p 1)]
  have sp : 0≤p 1-s := by dsimp only [s];linarith [min_le_right r (p 1)]
  let I (i : Fin 3) := Ioo (p i-s) (p i+s)
  have center (i) : p i∈I i := ⟨by linarith,by linarith⟩
  have coord {i} {z} (inside : z∈I i) : dist z (p i)<s := by
    rw [Real.dist_eq,abs_lt];exact ⟨by linarith [inside.1],by linarith [inside.2]⟩
  have good {t x z : ℝ} (ht : t∈I 0) (hx : x∈I 1) (hz : z∈I 2) := h (show (![t,x,z] : V)∈ball p r by
    apply (dist_pi_lt_iff hr).mpr;intro i;fin_cases i
    exact (coord ht).trans sr
    exact (coord hx).trans sr
    exact (coord hz).trans sr)
  filter_upwards [Metric.ball_mem_nhds p hs] with y inside
  have hy (i) : y i∈I i := by
    have e := (dist_pi_lt_iff hs).mp (Metric.mem_ball.mp inside) i
    rw [Real.dist_eq,abs_lt] at e;exact ⟨by linarith [e.1],by linarith [e.2]⟩
  let t := y 0
  obtain ⟨P,Q,rep⟩ := null_transport_potential (d:=d t) sp (lt_trans (center 1).1 (center 1).2)
    (lt_trans (center 2).1 (center 2).2) (fun x z=>w ![t,x,z]) (fun x z=>pd 2 w ![t,x,z])
    (fun _ hx _ hz=>(null_coordinate_slices (good (hy 0) hx hz).2.differentiableAt).2) (by
      intro x hx z hz
      have g := good (hy 0) hx hz
      apply (null_coordinate_slices (null_partial_analytic g.2 2).differentiableAt).1.congr_deriv
      apply (eq_div_iff (mul_ne_zero (by norm_num) (sp.trans_lt hx.1).ne')).mpr
      have e : 2*x*pd 1 (pd 2 w) ![t,x,z]+pd 2 w ![t,x,z]= -d t/x := g.1
      linarith only [e])
  have out : (![t,y 1,y 2] : V)=y := by funext i;fin_cases i <;> rfl
  have v₁ := rep (y 1) (hy 1) (y 2) (hy 2)
  have v₂ := rep (p 1) (center 1) (y 2) (hy 2)
  have v₃ := rep (y 1) (hy 1) (p 2) (center 2)
  have v₄ := rep (p 1) (center 1) (p 2) (center 2)
  rw [out] at v₁
  dsimp only [F,G,X,T,Z]
  rw [v₁,v₂,v₃,v₄]
  field_simp [(Real.sqrt_pos.mpr pos).ne',(Real.sqrt_pos.mpr (sp.trans_lt (hy 1).1)).ne',pos.ne',(sp.trans_lt (hy 1).1).ne'];ring

end
end Ericksen.OneTwist
