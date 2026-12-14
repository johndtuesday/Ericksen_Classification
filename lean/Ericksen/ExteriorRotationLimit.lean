import Ericksen.ExteriorUniformJets
import Ericksen.ExteriorPitchScaling
import Ericksen.ExteriorSignedLift

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- At the center of the common ball the readings of the original germs
converge along the same subsequence as the analytic representatives. -/
theorem RulerJetLimit.at_mark {d : V} {r : ℝ} {S : ℕ → V → RulerData} {T : V → RulerData}
    (lim : RulerJetLimit d r S T) (pr : 0<r) : Tendsto (fun n=>S n 0) atTop (𝓝 (T 0)) := by
  obtain ⟨F,eq,jets⟩:=lim.representatives
  have cv : TendstoUniformlyOn F T atTop (ball 0 r):=jets []
  exact (cv.tendsto_at (mem_ball_self pr)).congr fun n=>(eq n).2.1.self_of_nhds

/-- Uniformly bracket-bounded far-source sequences of actual matched screws
have a common-box smooth limit realized by an incompressible chart. Its two
generators are genuine rotations nonzero at the mark, with the same angular
parts and both original force slopes. The arbitrary axial labels and signed
frames of the sequence need no convergence hypotheses. -/
theorem escaping_rotation_limit {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {M : ℝ} (hm : 0≤M) :
    ∃ (q : V) (ρ : ℝ),s.rotation (s.field q)=0 ∧ (∀ x,speedSq s x=pitchSquare s+dot s.spin s.spin*orbitRadiusSq s q x) ∧ 0<ρ ∧
      ∀ (g : ℕ → BasedFrame d) (r : ℕ → ℝ) (k l : ℝ), (∀ n,0<r n) → Tendsto r atTop atTop →
      (∀ n,orbitRadiusSq s q (g n).chart.base.coords=(r n)^2) →
      (∀ n,r n*‖brackets (g n).state‖≤M) →
      (∀ n,forwardMatch (g n) s t ∧ forceSlope (placed (g n).chart) s (g n).chart.base.coords=k ∧
        forceSlope (inverseCoord (g n).chart) t (g n).point=l) →
      ∃ (φ : ℕ → ℕ) (T : V → RulerData) (f : BasedFrame d) (a b : Generator 0),
        StrictMono φ ∧ RulerJetLimit d ρ (fun n=>radiusRulers (g (φ n)) (r (φ n))) T ∧
        f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=(T 0).1 ∧ inverseCoord f.chart=inverseProjection ∘ T ∧
        f.axes=stateAxes d ∘ T ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
        a.rotation=s.rotation ∧ b.rotation=t.rotation ∧ a.spin≠0 ∧ b.spin≠0 ∧
        dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧ a.field 0≠0 ∧ b.field 0≠0 ∧
        forwardMatch f a b ∧ forceSlope (placed f.chart) a f.chart.base.coords=k ∧
        forceSlope (inverseCoord f.chart) b f.point=l := by
  obtain ⟨q,axis,_,profile⟩:=angular_speed_profile s ss
  obtain ⟨ρ,pr,ext⟩:=physical_radius_jet_limit iso pos inj hm
  refine ⟨q,ρ,axis,profile,pr,?_⟩
  intro g r k l pd far radial band physical
  obtain ⟨ψ,u,v,mono,uc,vc,sq⟩:=normalized_velocity_subsequence pos s t g (fun n=>(physical n).1)
    pd far (fun n=>by rw [profile,radial])
  obtain ⟨χ,incr,T,mem,jets,f,at0,base,state,inv,ax,reg⟩:=ext (g ∘ ψ) (r ∘ ψ)
    (fun n=>pd _) (fun n=>band _)
  let φ:=ψ ∘ χ
  let S:=fun n=>radiusRulers (g (φ n)) (r (φ n))
  let a : Generator 0:={s with translation:=u}
  let b : Generator 0:={t with translation:=v}
  have initial : Tendsto (fun n=>S n 0) atTop (𝓝 (T 0)):=jets.at_mark pr
  have large : Tendsto (r ∘ φ) atTop atTop:=far.comp (mono.comp incr).tendsto_atTop
  have lA : Tendsto (fun n=>(radiusGenerator s (g (φ n)).chart.base.coords (r (φ n))).translation) atTop (𝓝 u):=
    uc.comp incr.tendsto_atTop
  have lB : Tendsto (fun n=>(radiusGenerator t (g (φ n)).point (r (φ n))).translation) atTop (𝓝 v):=
    vc.comp incr.tendsto_atTop
  have law : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x:=mem_of_superset (ball_mem_nhds 0 pr) jets.law
  have germs n:=(radius_ruler_mark (g (φ n)) (pd (φ n)) pos inj).2.2
  have pushI:=rotation_push_at_limit germs law initial s.rotation t.rotation lA lB (by
    intro n; simpa only [Generator.field,zero_smul,zero_add] using
      radius_inverse_push (g (φ n)) s t (pd _) (physical _).1)
  have rev : ∀ᶠ x in 𝓝 f.point,fderiv ℝ (inverseCoord f.chart) x (b.field x)=a.field (inverseCoord f.chart x):=by
    rw [at0,inv]; simpa only [Generator.field,zero_smul,zero_add] using pushI
  have forward:=forward_push_of_inverse_germ f.chart a b rev
  have nonzero : a.field 0≠0:=by
    intro h
    have hu : u=0:=by simpa [a,Generator.field] using h
    apply ss; apply dotProduct_self_eq_zero.mp
    change dot s.spin s.spin=0
    simpa [hu,dot] using sq.symm
  have target : b.field 0≠0:=by
    intro h
    have eq:=rev.self_of_nhds
    have ib : inverseCoord f.chart f.point=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    rw [ib,base,at0,h,map_zero] at eq; exact nonzero eq.symm
  refine ⟨φ,T,f,a,b,mono.comp incr,jets,at0,base,state,inv,ax,reg,rfl,rfl,ss,ts,
    normalized_pitch_limit s _ large lA,normalized_pitch_limit t _ large lB,nonzero,target,forward,?_⟩
  have columns:=realized_mark_columns pos f at0 inv ax law.self_of_nhds
  have center : inverseProjection (T 0)=0:=mem.2.2.2
  have same : radiusRulers f 1 0=T 0:=by
    refine Prod.ext ?_ (Prod.ext columns.1 (Prod.ext columns.2 ?_))
    · rw [(radius_ruler_mark f zero_lt_one pos inj).1,state]; funext i; simp [dilation]
    · change (radiusRulers f 1 0).2.2.2=inverseProjection (T 0)
      simp [center,radiusRulers,chartReading]
  have slope n:=radius_mark_slopes pos inj (g (φ n)) (pd (φ n)) s t (physical _).1
  have kEq:=marked_state_force_limit (d:=d) (B:=stateStrain d) (fun i j=>(strain_entries_analytic d i j).1)
    initial lB (fun n=>(slope n).1.trans (physical _).2.1)
  have lEq:=marked_state_force_limit (d:=d) (B:=fun X=>(stateStrain d X).adjugate)
    (fun i j=>(strain_entries_analytic d i j).2) initial lB (fun n=>(slope n).2.trans (physical _).2.2)
  have lim:=radius_mark_slopes pos inj f zero_lt_one a b forward
  simp only [same,at0,inv_one,one_smul,Generator.field,smul_zero,map_zero,zero_add] at lim
  exact ⟨lim.1.symm.trans kEq,by simpa only [at0] using lim.2.symm.trans lEq⟩

end
end Ericksen.Plane.ScrewExterior
