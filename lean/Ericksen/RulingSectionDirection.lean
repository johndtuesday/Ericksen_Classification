import Ericksen.BasedRulingSeedPatch
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- A continuous unit vector in the physical shape kernel retains the
specified orientation on a neighborhood of its marked parameter. -/
theorem ruling_oriented_section {Z : Type*} [TopologicalSpace Z] {z : Z} {C J : Z→V}
    {e : Fin 3→V→V} {k : V→ℝ} (cj : ContinuousAt J z) (cd : ContinuousAt (fun w=>e 0 (C w)) z)
    (base : J z=e 0 (C z))
    (sh : ∀ᶠ w in 𝓝 z,gram (fun i=>e i (C w)) (fun _=>1) ∧ k (C w)≠0 ∧
      Tilt.dir (e 0) (e 2) (C w)=0 ∧ Tilt.dir (e 1) (e 2) (C w)=k (C w) • e 1 (C w))
    (ker : ∀ᶠ w in 𝓝 z,dot (J w) (J w)=1 ∧ dot (J w) (e 2 (C w))=0 ∧ fderiv ℝ (e 2) (C w) (J w)=0) :
    ∀ᶠ w in 𝓝 z,J w=e 0 (C w) := by
  let a (w : Z):=dot (J w) (e 0 (C w))
  have ca : ContinuousAt a z:=by
    have d (i : Fin 3):=(continuousAt_pi.mp cj i).mul (continuousAt_pi.mp cd i)
    simpa only [a,dot,Fin.sum_univ_three] using ((d 0).add (d 1)).add (d 2)
  have data:=(sh.and ker).mono fun w ⟨s,h⟩=>ruling_unit_kernel_sign s.1 s.2.1 s.2.2.1 s.2.2.2 h.1 h.2.1 h.2.2
  have sign:=ruling_orientation_germ ca (data.mono fun _ h=>h.2)
  have one : a z=1:=by simpa only [a,base] using sh.self_of_nhds.1 0 0
  filter_upwards [data,sign] with w h sw
  calc
    J w=a w • e 0 (C w):=h.1
    _=_:=by rw [sw,one,one_smul]

/-- On the transported transverse section the unit velocity is the
original oriented principal field at every nearby clock and label. -/
theorem ruling_section_direction {X n : V→V} {L : V→ℝ} {e : Fin 3→V→V} {k : V→ℝ}
    {σ : ℝ×ℝ→V} {v : ℝ×ℝ→ℝ×ℝ} (mark : σ (0,0)=0)
    (cs : ContinuousAt σ (0,0)) (cv : ContinuousAt v (0,0)) (sx : ContDiffAt ℝ 2 X 0)
    (sn : ContDiffAt ℝ 2 n (X 0)) (sl : ContDiffAt ℝ 1 L 0) (en : e 2=n)
    (cd : ContinuousAt (e 0) (X 0)) (chart : normalChart X (n ∘ X) L 0)
    (rank : ∀ᶠ y in 𝓝 (0:V),Function.Injective (fderiv ℝ X y))
    (law : ∀ᶠ y in 𝓝 (0:V),clockSpacingAt X (n ∘ X) L y)
    (fr : ∀ᶠ y in 𝓝 (X 0),gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
      Tilt.dir (e 0) n y=0 ∧ Tilt.dir (e 1) n y=k y • e 1 y)
    (vel : rulingLeafVector X (v (0,0)) (σ (0,0))=e 0 (X (σ (0,0))))
    (seed : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),rulingShapeMap X (n ∘ X) (σ z) (v z)=0 ∧
      dot (rulingLeafVector X (v z) (σ z)) (rulingLeafVector X (v z) (σ z))=1) :
    ∀ᶠ w in 𝓝 ((0:ℝ),(0:ℝ)),let p:=normalStep w.1 (σ (0,w.2))
      rulingLeafVector X (v (0,w.2)) p=e 0 (X p) := by
  let a : ℝ×ℝ:=(0,0)
  let S (w : ℝ×ℝ):=((0:ℝ),w.2)
  let P (w : ℝ×ℝ):=normalStep w.1 (σ (S w))
  let C (w : ℝ×ℝ):=X (P w)
  let J (w : ℝ×ℝ):=rulingLeafVector X (v (S w)) (P w)
  have p0 : P a=0 :=by change σ (0,0)+0 • basisVector 0=0; rw [mark,zero_smul,add_zero]
  have sa : ContinuousAt S a:=continuousAt_const.prodMk continuousAt_snd
  have cseed : ContinuousAt (fun w=>σ (S w)) a:=(show ContinuousAt σ (S a) from cs).comp sa
  have pv : ContinuousAt P a:=cseed.add (continuousAt_fst.smul continuousAt_const)
  have lp : Tendsto P (𝓝 a) (𝓝 0):=by simpa only [p0] using pv.tendsto
  have lc:=sx.continuousAt.tendsto.comp lp
  have tlim : Tendsto (fun w : ℝ×ℝ=>(w.1,σ (S w))) (𝓝 a) (𝓝 (0,0)):=
    (show Tendsto Prod.fst (𝓝 a) (𝓝 (0:ℝ)) from continuousAt_fst).prodMk_nhds (by simpa only [show S a=(0,0) from rfl,mark] using cseed.tendsto)
  have vc : ContinuousAt (fun w=>v (S w)) a:=(show ContinuousAt v (S a) from cv).comp sa
  have pc (i : Fin 3) : ContinuousAt (fun w=>pd i X (P w)) a:=(show ContinuousAt (pd i X) (P a) by rw [p0]; exact (normal_pd_regular (k:=1) sx i).continuousAt).comp pv
  have cj : ContinuousAt J a:=((continuousAt_fst.comp vc).smul (pc 1)).add ((continuousAt_snd.comp vc).smul (pc 2))
  apply ruling_oriented_section (C:=C) (J:=J) (e:=e) (k:=k) cj
  · change Tendsto _ _ (𝓝 (e 0 (X (P a)))); rw [p0]; exact cd.tendsto.comp lc
  · change rulingLeafVector X (v (0,0)) (P a)=e 0 (X (P a)); rw [p0,←mark]; exact vel
  · simpa only [en] using lc.eventually fr
  · have tr:=spacing_preserves_kernel_and_length sx (sn.comp 0 sx) sl chart rank law
    filter_upwards [tlim.eventually tr,sa.tendsto.eventually seed,lp.eventually (sx.eventually (by decide)),
      lc.eventually (sn.eventually (by decide)),lp.eventually (eventually_eventually_nhds.mpr chart),lp.eventually rank] with w trans hs rx rn ch inj
    have h:=trans (v (S w))
    refine ⟨(h.2 hs.1).trans hs.2,?_,?_⟩
    · change dotProduct (_+_) (e 2 (X (P w)))=0
      rw [en,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm (pd 1 X _) _,dotProduct_comm (pd 2 X _) _,
        show dotProduct (n (X (P w))) (pd 1 X (P w))=0 from ch.self_of_nhds.2.2.2 1 (by decide),
        show dotProduct (n (X (P w))) (pd 2 X (P w))=0 from ch.self_of_nhds.2.2.2 2 (by decide)]; simp
    · rw [en]; exact (ruling_kernel_iff_normal (rx.differentiableAt (by decide)) (rn.differentiableAt (by decide)) ch inj _).mp (h.1.mp hs.1)

end
end Ericksen.Repeated
