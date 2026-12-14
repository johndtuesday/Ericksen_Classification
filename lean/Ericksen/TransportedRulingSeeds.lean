import Ericksen.OrientedRulingCurves
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Push a horizontal coordinate velocity through the Euclidean development. -/
theorem ruling_horizontal_velocity (X : V→V) (y : V) (v : ℝ×ℝ) :
    fderiv ℝ X y (v.1 • basisVector 1+v.2 • basisVector 2)=rulingLeafVector X v y := by
  simp only [map_add,map_smul,rulingLeafVector,pd]

/-- The coordinate kernel exactly detects a zero derivative of the physical
normal in the corresponding tangent direction of an immersed leaf. -/
theorem ruling_kernel_iff_normal {X n : V→V} {L : V→ℝ} {y : V} (dx : DifferentiableAt ℝ X y)
    (dn : DifferentiableAt ℝ n (X y)) (chart : normalChart X (n ∘ X) L y)
    (rank : Function.Injective (fderiv ℝ X y)) (v : ℝ×ℝ) :
    rulingShapeMap X (n ∘ X) y v=0 ↔ fderiv ℝ n (X y) (rulingLeafVector X v y)=0 := by
  let S:=rulingShapeMap X (n ∘ X) y v
  have eq : fderiv ℝ n (X y) (rulingLeafVector X v y)=rulingLeafVector X S y := by
    rw [←ruling_shape_vector (dn.comp y dx) chart rank,←ruling_horizontal_velocity,←ruling_horizontal_velocity,
      fderiv_comp y dn dx,ContinuousLinearMap.comp_apply]
  rw [eq]
  change S=0 ↔ rulingLeafVector X S y=0
  constructor
  · rintro h; simp [h,rulingLeafVector]
  · intro h
    rw [←ruling_horizontal_velocity] at h
    have z:=rank (h.trans (map_zero _).symm)
    exact Prod.ext (by simpa [basisVector] using congrFun z 1) (by simpa [basisVector] using congrFun z 2)

/-- Transport a family of arclength seed curves through the normal chart.
Each seed is specified only by its horizontal derivative, unit speed, and
shape-kernel membership on the initial curves. The developed maps on all
nearby slices are affine in the original arclength parameter. -/
theorem transported_ruling_seeds {B : Type*} [TopologicalSpace B] {b : B} {X n : V→V} {L : V→ℝ}
    {e : Fin 3→V→V} {k : V→ℝ} {x : V} {σ : ℝ×B→V} {v : ℝ×B→ℝ×ℝ}
    (mark : σ (0,b)=x) (cσ : ContinuousAt σ (0,b)) (cv : ContinuousAt v (0,b))
    (sx : ContDiffAt ℝ 2 X x) (sn : ContDiffAt ℝ 2 n (X x)) (sl : ContDiffAt ℝ 1 L x)
    (chart : normalChart X (n ∘ X) L x) (rank : ∀ᶠ y in 𝓝 x,Function.Injective (fderiv ℝ X y))
    (law : ∀ᶠ y in 𝓝 x,clockSpacingAt X (n ∘ X) L y)
    (en : e 2=n) (sd : ContDiffAt ℝ 1 (e 0) (X x))
    (frame : ∀ᶠ y in 𝓝 (X x),gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
      Tilt.dir (e 0) n y=0 ∧ Tilt.dir (e 1) n y=k y • e 1 y ∧ Tilt.dir (e 0) (e 0) y=0)
    (seed : ∀ᶠ z in 𝓝 ((0:ℝ),b),HasDerivAt (fun r=>σ (r,z.2)) ((v z).1 • basisVector 1+(v z).2 • basisVector 2) z.1 ∧
      rulingShapeMap X (n ∘ X) (σ z) (v z)=0 ∧ dot (rulingLeafVector X (v z) (σ z)) (rulingLeafVector X (v z) (σ z))=1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ),b),let t:=z.2.1; let s:=z.2.2
      X (normalStep t (σ (z.1,s)))=X (normalStep t (σ (0,s)))+z.1 • rulingLeafVector X (v (0,s)) (normalStep t (σ (0,s))) := by
  let a : ℝ×ℝ×B := (0,0,b)
  let seedAt (z : ℝ×ℝ×B):=(z.1,z.2.2)
  let p (z : ℝ×ℝ×B):=normalStep z.2.1 (σ (seedAt z))
  let q (z : ℝ×ℝ×B):=X (p z)
  let J (z : ℝ×ℝ×B):=rulingLeafVector X (v (seedAt z)) (p z)
  have p0 : p a=x := by simp [p,a,seedAt,normalStep,mark]
  have ca : ContinuousAt seedAt a:=continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
  have cσa : ContinuousAt (fun z=>σ (seedAt z)) a:=(show ContinuousAt σ (seedAt a) from cσ).comp ca
  have cp : ContinuousAt p a:=cσa.add ((continuousAt_fst.comp continuousAt_snd).smul continuousAt_const)
  have lp : Tendsto p (𝓝 a) (𝓝 x):=by simpa only [p0] using cp.tendsto
  have cq : ContinuousAt q a := (show ContinuousAt X (p a) by rw [p0];exact sx.continuousAt).comp cp
  have cj : ContinuousAt J a := by
    have vel : ContinuousAt (fun z=>v (seedAt z)) a := (show ContinuousAt v (seedAt a) from cv).comp ca
    have jets (i : Fin 3) : ContinuousAt (fun z=>pd i X (p z)) a:=(show ContinuousAt (pd i X) (p a) by rw [p0];exact (normal_pd_regular (k:=1) sx i).continuousAt).comp cp
    exact ((continuousAt_fst.comp vel).smul (jets 1)).add ((continuousAt_snd.comp vel).smul (jets 2))
  have time : Tendsto (fun z : ℝ×ℝ×B=>(z.2.1,σ (seedAt z))) (𝓝 a) (𝓝 (0,x)) := by
    have atSeed : σ (seedAt a)=x:=mark
    simpa only [atSeed] using (continuousAt_fst.comp continuousAt_snd).tendsto.prodMk_nhds cσa.tendsto
  have q0 : q a=X x:=congrArg X p0
  have tr:=spacing_preserves_kernel_and_length sx (sn.comp x sx) sl chart rank law
  have fr : ∀ᶠ y in 𝓝 (q a),gram (fun i=>e i y) (fun _=>1) ∧ k y≠0 ∧
      Tilt.dir (e 0) (e 2) y=0 ∧ Tilt.dir (e 1) (e 2) y=k y • e 1 y ∧ Tilt.dir (e 0) (e 0) y=0 := by simpa only [en,q0] using frame
  have lin:=ruling_affine_curve_family (q:=q) (J:=J) cq cj (show ContDiffAt ℝ 1 (e 0) (q a) by rwa [q0]) fr
  apply (lin ?_).mono fun z h=>h.2
  have lq : Tendsto q (𝓝 a) (𝓝 (X x)):=by simpa only [q0] using cq.tendsto
  filter_upwards [ca.tendsto.eventually seed,time.eventually tr,lp.eventually (sx.eventually (by decide)),
    lq.eventually (sn.eventually (by decide)),lp.eventually (eventually_eventually_nhds.mpr chart),lp.eventually rank] with z h trp rx rn ch inj
  have shape:=(trp (v (seedAt z))).1.mp h.2.1
  have length:=((trp (v (seedAt z))).2 h.2.1).trans h.2.2
  have dσ:=h.1.add_const (z.2.1 • basisVector (0:Fin 3))
  have d:=rx.differentiableAt (by decide)
  have dq:=d.hasFDerivAt.comp_hasDerivAt z.1 dσ
  rw [ruling_horizontal_velocity] at dq
  refine ⟨dq,length,?_,?_⟩
  · change dotProduct (_+_) (e 2 (q z))=0
    rw [en,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm (pd 1 X _) _,dotProduct_comm (pd 2 X _) _,
      show dotProduct (n (q z)) (pd 1 X (p z))=0 from ch.self_of_nhds.2.2.2 1 (by decide),
      show dotProduct (n (q z)) (pd 2 X (p z))=0 from ch.self_of_nhds.2.2.2 2 (by decide)];simp
  · rw [en]
    exact (ruling_kernel_iff_normal d (rn.differentiableAt (by decide)) ch inj _).mp shape

end
end Ericksen.Repeated
