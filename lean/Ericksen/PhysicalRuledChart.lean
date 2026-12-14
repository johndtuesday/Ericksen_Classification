import Ericksen.RulingTransverseTangent
import Ericksen.RuledLapseIntegration
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open Ericksen.Compatibility Ericksen.OneTwist
open scoped ContDiff
noncomputable section


/-- Reparametrize the two leaf labels, preserving the original normal
clock and its physical velocity at every differentiability point. -/
theorem ruling_clock_velocity {X : V→V} {σ : ℝ×ℝ→V} {y : V}
    (ds : DifferentiableAt ℝ σ (y 1,y 2))
    (dx : DifferentiableAt ℝ X (normalStep (y 0) (σ (y 1,y 2)))) :
    pd 0 (fun w : V=>X (normalStep (w 0) (σ (w 1,w 2)))) y=pd 0 X (normalStep (y 0) (σ (y 1,y 2))) := by
  let pr (i : Fin 3) : V→L[ℝ]ℝ:=ContinuousLinearMap.proj i
  have data:=ds.hasFDerivAt.comp y ((pr 1).hasFDerivAt.prodMk (pr 2).hasFDerivAt)
  have jet:=dx.hasFDerivAt.comp y (data.add ((pr 0).smulRight (basisVector 0)).hasFDerivAt)
  unfold pd
  rw [show fderiv ℝ (fun w : V=>X (normalStep (w 0) (σ (w 1,w 2)))) y=_ from jet.fderiv]
  simp [pr,basisVector]

/-- A physical ruled chart on the nonplanar locus. Its first axis is the
pressure clock, its second is signed arclength, and its third labels the
rulings. The section, frame, positive lapse, and strain share the same chart. -/
def physicalRuledChart (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ (e : Fin 3→V→V) (p : V→ℝ) (Y : PartialHomeomorph V V) (C : ℝ×ℝ→V) (H : V→ℝ),
    Y 0=x ∧ (0:V)∈Y.source ∧ x∈Y.target ∧ ContDiffAt ℝ 2 Y 0 ∧ ContDiffAt ℝ 2 Y.symm x ∧
    Function.Injective (fderiv ℝ Y 0) ∧ ContDiffAt ℝ 2 C (0,0) ∧ ContDiffAt ℝ 2 H 0 ∧
    (∀ i,ContDiffAt ℝ 2 (e i) x) ∧ pressureBalances (fun y=>simpleLineProjector m s (A y)) p x ∧
    C (0,0)=x ∧
    (∃ k : V→ℝ,ContDiffAt ℝ 2 k x ∧ ∀ᶠ q in 𝓝 x,k q≠0 ∧ Tilt.dir (e 0) (e 2) q=0 ∧
      Tilt.dir (e 1) (e 2) q=k q • e 1 q ∧ along (e 0) k q= -dot (Tilt.dir (e 1) (e 0) q) (e 1 q)*k q) ∧
    (∃ a b : ℝ×ℝ→ℝ,ContinuousAt a (0,0) ∧ ContinuousAt b (0,0) ∧
      ∀ᶠ y in 𝓝 (0:V),H y=a (y 0,y 2)+y 1*b (y 0,y 2)) ∧
    (∃ a b : ℝ×ℝ→ℝ,ContinuousAt a (0,0) ∧ ContinuousAt b (0,0) ∧
      ∀ᶠ y in 𝓝 (0:V),0<ruledLeafArea Y y ∧ ruledLeafArea Y y=a (y 0,y 2)+y 1*b (y 0,y 2) ∧ pd 1 Y y=e 0 (Y y)) ∧
    ∀ᶠ y in 𝓝 (0:V),let q:=C (y 0,y 2)
      Y y=q+y 1 • e 0 q ∧ (∀ i,e i (Y y)=e i q) ∧ A (Y y)=A q ∧
      0<H y ∧ p (Y y)+Real.log (H y)=0 ∧ pd 0 Y y=H y • e 2 (Y y) ∧
      dot (e 2 (Y y)) (pd 2 Y y)=0 ∧ gram (fun i=>e i (Y y)) (fun _=>1) ∧ simpleLineProjector m s (A (Y y))=vecMulVec (e 2 (Y y)) (e 2 (Y y))

/-- Straight physical segments and their compatible pressure-normal chart
give an open ruled chart with an actual C² inverse and a common transverse section. -/
theorem physical_ruled_chart_of_germ {A : V→Mat} {m s : ℝ} {x : V}
    (g : doubleRulingGerm A m s x) : physicalRuledChart A m s x := by
  obtain ⟨e,k,u,p,se,sk,_,bal,f,hc,ray⟩:=g
  obtain ⟨X,L,b,src,_,sx,si,sl,ch,clock,_⟩:=hc
  subst x
  have geom:=f.mono fun _ h=>And.intro (show dot _ _=1 from h.1 0 0) (And.intro (show dot _ _=0 from h.1 0 2) (h.2.2.2.2.2.1 2))
  have rank:=clock.mono fun _ h=>h.1
  have law:=clock.mono fun _ h=>h.2.2
  obtain ⟨σ,v,mark,ss,cv,inj,seed⟩:=based_ruling_seed_patch X (e 2) (e 0) L src sx si rank.self_of_nhds (se 2) (se 0) ch geom (ray.mono fun _ h=>h.1 0)
  let P (y : V):=normalStep (y 0) (σ (y 1,y 2))
  let Y (y : V):=X (P y)
  let T (z : ℝ×ℝ):=normalStep z.1 (σ (0,z.2))
  let C (z : ℝ×ℝ):=X (T z)
  have p0 : P 0=0 :=by change σ (0,0)+0 • basisVector 0=0; rw [mark,zero_smul,add_zero]
  have t0 : T (0,0)=0 :=by change σ (0,0)+0 • basisVector 0=0; rw [mark,zero_smul,add_zero]
  have c0 : C (0,0)=X 0:=congrArg X t0
  have y0 : Y 0=X 0:=congrArg X p0
  have coord (i : Fin 3) : ContDiffAt ℝ 2 (fun y : V=>y i) 0:=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff.contDiffAt
  have sp : ContDiffAt ℝ 2 P 0:=(ss.comp (f:=fun y : V=>(y 1,y 2)) 0 ((coord 1).prodMk (coord 2))).add ((coord 0).smul contDiffAt_const)
  have sy : ContDiffAt ℝ 2 Y 0:=(show ContDiffAt ℝ 2 X (P 0) by rw [p0];exact sx.of_le (by decide)).comp _ sp
  have st : ContDiffAt ℝ 2 T (0,0):=(ss.comp (f:=fun z : ℝ×ℝ=>((0:ℝ),z.2)) (0,0) (contDiffAt_const.prodMk contDiffAt_snd)).add (contDiffAt_fst.smul contDiffAt_const)
  have sc : ContDiffAt ℝ 2 C (0,0):=(show ContDiffAt ℝ 2 X (T (0,0)) by rw [t0];exact sx.of_le (by decide)).comp _ st
  have sh : ContDiffAt ℝ 2 (L ∘ P) 0:=(show ContDiffAt ℝ 2 L (P 0) by rw [p0];exact sl.of_le (by decide)).comp _ sp
  have frame:=f.mono fun _ h=>And.intro h.1 (And.intro h.2.1 (And.intro (h.2.2.2.2.2.1 2) (And.intro h.2.2.2.2.2.2.1 (h.2.2.2.2.2.1 0))))
  have sec:=ruling_section_direction mark ss.continuousAt cv (sx.of_le (by decide)) (se 2) (sl.of_le (by decide)) rfl (se 0).continuousAt ch rank law
    (frame.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) seed.self_of_nhds.2.2.1 (seed.mono fun _ h=>h.2.2.2)
  have lines:=transported_ruling_seeds mark ss.continuousAt cv (sx.of_le (by decide)) (se 2) (sl.of_le (by decide)) ch rank law
    rfl ((se 0).of_le (by decide)) frame (seed.mono fun _ h=>⟨h.2.1,h.2.2.2⟩)
  obtain ⟨E,he,srcE,tgtE,invE⟩:=ruling_chart_inverse sy inj
  have lp : Tendsto P (𝓝 0) (𝓝 0):=by simpa only [p0] using sp.continuousAt.tendsto
  have ly : Tendsto Y (𝓝 0) (𝓝 (X 0)):=by simpa only [y0] using sy.continuousAt.tendsto
  have lc : Tendsto (fun y : V=>C (y 0,y 2)) (𝓝 0) (𝓝 (X 0)):=
    (show Tendsto C (𝓝 (0,0)) (𝓝 (X 0)) by simpa only [c0] using sc.continuousAt.tendsto).comp ((coord 0).continuousAt.prodMk (coord 2).continuousAt)
  have chartData : ∀ᶠ y in 𝓝 (0:V),let q:=C (y 0,y 2)
      Y y=q+y 1 • e 0 q ∧ (∀ i,e i (Y y)=e i q) ∧ A (Y y)=A q ∧
      0<(L (P y)) ∧ p (Y y)+Real.log ((L (P y)))=0 ∧ pd 0 Y y=(L (P y)) • e 2 (Y y) ∧
      dot (e 2 (Y y)) (pd 2 Y y)=0 ∧ gram (fun i=>e i (Y y)) (fun _=>1) ∧ simpleLineProjector m s (A (Y y))=vecMulVec (e 2 (Y y)) (e 2 (Y y)) := by
    have perm : Tendsto (fun y : V=>(y 1,y 0,y 2)) (𝓝 0) (𝓝 ((0:ℝ),(0:ℝ),(0:ℝ))):=
      (coord 1).continuousAt.prodMk_nhds ((coord 0).continuousAt.prodMk_nhds (coord 2).continuousAt)
    filter_upwards [perm.eventually lines,((coord 0).continuousAt.prodMk_nhds (coord 2).continuousAt).eventually sec,
      ((coord 1).continuousAt.prodMk_nhds lc).eventually ray,lp.eventually ch,lp.eventually clock,
      ((coord 1).continuousAt.prodMk_nhds (coord 2).continuousAt).eventually (ss.eventually (by decide)),
      ((coord 1).continuousAt.prodMk_nhds (coord 2).continuousAt).eventually (eventually_eventually_nhds.mpr (seed.mono fun _ h=>h.1)),
      lp.eventually (eventually_eventually_nhds.mpr ch),lp.eventually (sx.eventually (by decide)),ly.eventually f] with y affine dir h nc cl rs zero localCh rx fr
    have eq : Y y=C (y 0,y 2)+y 1 • e 0 (C (y 0,y 2)):=affine.trans (by rw [dir])
    refine ⟨eq,?_,?_,nc.1,cl.2.1,?_,?_,fr.1,fr.2.2.1⟩
    · rw [eq]; exact h.1
    · rw [eq]; exact h.2.2
    · exact (ruling_clock_velocity (rs.differentiableAt (by decide)) (rx.differentiableAt (by decide))).trans nc.2.2.1
    · exact ruling_transverse_tangent (rs.differentiableAt (by decide)) zero (rx.differentiableAt (by decide)) localCh

  have lin:=chartData.mono fun _ h=>h.1
  have curv:=ruled_surface_second (R:=e 0 ∘ C) (sc.of_le (by decide))
    (((show ContDiffAt ℝ 2 (e 0) (C (0,0)) by rw [c0];exact se 0).comp _ sc).of_le (by decide)) lin
  have fixed : ∀ᶠ y in 𝓝 (0:V),P y 0=y 0:=by
    filter_upwards [((coord 1).continuousAt.prodMk_nhds (coord 2).continuousAt).eventually seed] with y h
    change σ (y 1,y 2) 0+y 0*basisVector 0 0=y 0; simp [h.1,basisVector]
  have aff:=ruled_lapse_affine sh (by
    filter_upwards [lp.eventually (sl.eventually (by decide)),lp.eventually (sx.eventually (by decide)),sp.eventually (by decide),
      eventually_eventually_nhds.mpr fixed,lp.eventually law,curv] with y rl rx rp fix l d
    exact ruling_lapse_second (rl.of_le (by decide)) (rx.of_le (by decide)) rp fix l d)
  have area:=ruled_area_affine sy inj sc (by rw [c0];exact se) (chartData.mono fun _ h=>⟨h.1,h.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩)
  refine ⟨e,p,E,C,L ∘ P,?_,srcE,by rwa [←y0],?_,by rwa [←y0],?_,sc,sh,se,bal,c0,?_,aff,?_,?_⟩
  · change (E:V→V) 0=X 0; rw [he,y0]
  · rwa [he]
  · rwa [he]
  · exact ⟨k,sk,f.mono fun _ h=>⟨h.2.1,h.2.2.2.2.2.1 2,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩⟩
  · rwa [he]
  · rwa [he]

end
end Ericksen.Repeated
