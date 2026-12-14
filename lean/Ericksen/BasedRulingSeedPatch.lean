import Ericksen.RulingSeedImmersion
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Select an immersed arclength ruling-coordinate patch on the *initial*
leaf of the supplied normal chart. The first seed parameter measures length.
The second is a transverse label. The resulting three-variable normal
extension has full rank at the marked point. -/
theorem based_ruling_seed_patch :
  ∀ (X : PartialHomeomorph V V) (n D : V→V) (L : V→ℝ), (0:V)∈X.source →
    ContDiffAt ℝ 3 X 0 → ContDiffAt ℝ 3 X.symm (X 0) → Function.Injective (fderiv ℝ X 0) →
    ContDiffAt ℝ 2 n (X 0) → ContDiffAt ℝ 2 D (X 0) → normalChart X (n ∘ X) L 0 →
    (∀ᶠ y in 𝓝 (X 0), dot (D y) (D y)=1 ∧ dot (D y) (n y)=0 ∧ fderiv ℝ n y (D y)=0) →
    (∀ᶠ z in 𝓝 ((0:ℝ),X 0),D (z.2+z.1 • D z.2)=D z.2) →
    ∃ (σ : ℝ×ℝ→V) (v : ℝ×ℝ→ℝ×ℝ), σ (0,0)=0 ∧ ContDiffAt ℝ 2 σ (0,0) ∧ ContinuousAt v (0,0) ∧
      Function.Injective (fderiv ℝ (fun y : V=>X (normalStep (y 0) (σ (y 1,y 2)))) 0) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),σ z 0=0 ∧
        HasDerivAt (fun r=>σ (r,z.2)) ((v z).1 • basisVector 1+(v z).2 • basisVector 2) z.1 ∧
        rulingLeafVector X (v z) (σ z)=D (X (σ z)) ∧ rulingShapeMap X (n ∘ X) (σ z) (v z)=0 ∧
        dot (rulingLeafVector X (v z) (σ z)) (rulingLeafVector X (v z) (σ z))=1 := by
  intro X n D L src sx si rank sn sd ch geom rays
  let q:=X (0:V)
  let B (y : V):=fderiv ℝ X.symm y (D y)
  have inv:=inverse_ruling_direction src sx si rank ch (geom.mono fun _ h=>h.2.1)
  have base:=inv.self_of_nhds
  have nz : B q≠0 := by
    intro h
    have empty : D q=0 := by
      rw [←base.2.1]; change fderiv ℝ X (X.symm q) (B q)=0; rw [h,map_zero]
    have unit:=geom.self_of_nhds.1
    change dot (D q) (D q)=1 at unit
    simp [empty,dot] at unit
  obtain ⟨j,hj,pivot⟩:=ruling_transverse_pivot (b:=B q) base.2.2 nz
  let axis (s : ℝ):=s • basisVector j
  let c (s : ℝ):=X (axis s)
  let G (z : ℝ×ℝ):=c z.2+z.1 • D (c z.2)
  let σ (z : ℝ×ℝ):=X.symm (G z)
  let v (z : ℝ×ℝ):=((B (G z)) 1,(B (G z)) 2)
  have a0 : axis 0=0 :=zero_smul .. 
  have c0 : c 0=q:=congrArg X a0
  have g0 : G (0,0)=q := by change c 0+0 • D (c 0)=q; rw [zero_smul,add_zero,c0]
  have mark : σ (0,0)=0 :=by change X.symm (G (0,0))=0; rw [g0]; exact X.left_inv src
  have sa : ContDiff ℝ 2 axis:=contDiff_id.smul contDiff_const
  have sc : ContDiffAt ℝ 2 c 0:=(show ContDiffAt ℝ 2 X (axis 0) by rw [a0]; exact sx.of_le (by decide)).comp 0 sa.contDiffAt
  have cc : ContDiffAt ℝ 2 (fun z : ℝ×ℝ=>c z.2) (0,0):=sc.comp (f:=Prod.snd) ((0:ℝ),(0:ℝ)) contDiffAt_snd
  have sg : ContDiffAt ℝ 2 G (0,0):=cc.add (contDiffAt_fst.smul ((show ContDiffAt ℝ 2 D (c 0) by rwa [c0]).comp (f:=fun z : ℝ×ℝ=>c z.2) (0,0) cc))
  have ss : ContDiffAt ℝ 2 σ (0,0):=(show ContDiffAt ℝ 2 X.symm (G (0,0)) by rw [g0];exact si.of_le (by decide)).comp _ sg
  have cb : ContinuousAt B q:=by
    exact ((si.fderiv_right (m:=1) (by decide)).clm_apply (sd.of_le (by decide : (1:WithTop ℕ∞)≤2))).continuousAt
  have cg : Tendsto G (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 q):=by simpa only [g0] using sg.continuousAt.tendsto
  have cvb:=cb.tendsto.comp cg
  have cv : ContinuousAt v (0,0) :=by
    change Tendsto _ _ (𝓝 ((B (G (0,0))) 1,(B (G (0,0))) 2))
    rw [g0]; exact ((continuous_apply (1:Fin 3)).tendsto _ |>.comp cvb).prodMk_nhds
      ((continuous_apply (2:Fin 3)).tendsto _ |>.comp cvb)
  have raylim : Tendsto (fun z : ℝ×ℝ=>(z.1,c z.2)) (𝓝 (0,0)) (𝓝 (0,q)):=by
    simpa only [c0] using (show ContinuousAt Prod.fst ((0:ℝ),(0:ℝ)) from continuousAt_fst).tendsto.prodMk_nhds cc.continuousAt.tendsto
  have derivs : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),HasDerivAt (fun r=>σ (r,z.2)) (B (G z)) z.1 := by
    filter_upwards [raylim.eventually rays,cg.eventually (si.eventually (by decide))] with z rd ri
    have line : HasDerivAt (fun r : ℝ=>c z.2+r • D (c z.2)) (D (c z.2)) z.1 := by
      simpa using (hasDerivAt_const z.1 (c z.2)).add ((hasDerivAt_id z.1).smul_const (D (c z.2)))
    have curve:=(ri.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt z.1 line
    change D (G z)=D (c z.2) at rd
    simpa only [σ,B,rd] using curve
  have axisEq : (fun s=>σ (0,s)) =ᶠ[𝓝 (0:ℝ)] axis := by
    have mem:=sa.continuous.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (axis 0),y∈X.source by rw [a0];exact X.open_source.mem_nhds src)
    filter_upwards [mem] with s hs; simpa [σ,G,c] using X.left_inv hs
  have flat:=ruling_transport_constant (H:=fun r s=>σ (r,s) 0) (x:=(0:ℝ)) (by
    filter_upwards [derivs,cg.eventually inv] with z hd hi
    have d:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 0).hasFDerivAt.comp_hasDerivAt z.1 hd
    simpa only [ContinuousLinearMap.proj_apply,show B (G z) 0=0 from hi.2.2] using d)
  have reg0 : HasDerivAt (fun s=>σ (0,s)) (basisVector j) 0:=by
    apply HasDerivAt.congr_of_eventuallyEq _ axisEq
    simpa [axis] using (hasDerivAt_id (0:ℝ)).smul_const (basisVector j)
  have dr0 : HasDerivAt (fun r=>σ (r,0)) (B q) 0:=by simpa only [g0] using derivs.self_of_nhds
  have rankY:=ruling_extended_immersion mark (sx.differentiableAt (by decide)) rank (ss.differentiableAt (by decide)) dr0 reg0 pivot
  refine ⟨σ,v,mark,ss,cv,rankY,?_⟩
  have ls : Tendsto σ (𝓝 (0,0)) (𝓝 0):=by simpa only [mark] using ss.continuousAt.tendsto
  filter_upwards [flat,continuous_snd.continuousAt.tendsto.eventually axisEq,derivs,cg.eventually inv,
    cg.eventually geom,cg.eventually (sn.eventually (by decide)),ls.eventually (sx.eventually (by decide)),
    ls.eventually (eventually_eventually_nhds.mpr ch),ls.eventually (clock_chart_immersion (sx.of_le (by decide)) rank)] with z hflat axis0 hd hi gg rN rx chart inj
  have rec : X (σ z)=G z:=hi.1
  have decomp := ruling_horizontal_components (b:=B (G z)) hi.2.2
  have phys : rulingLeafVector X (v z) (σ z)=D (X (σ z)) := by
    rw [←ruling_horizontal_velocity,←show B (G z)=(v z).1 • basisVector 1+(v z).2 • basisVector 2 from decomp,rec]
    exact hi.2.1
  refine ⟨?_,decomp ▸ hd,phys,?_,?_⟩
  · rw [hflat,axis0]; simp [axis,basisVector,Ne.symm hj]
  · apply (ruling_kernel_iff_normal (rx.differentiableAt (by decide)) (by rw [rec]; exact rN.differentiableAt (by decide)) chart inj _).mpr
    rw [phys,rec]; exact gg.2.2
  · rw [phys,rec]; exact gg.1

end
end Ericksen.Repeated
