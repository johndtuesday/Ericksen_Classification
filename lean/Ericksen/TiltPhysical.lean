import Ericksen.TiltKilling

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

private theorem div_congr {X Y : V → V} {x : V} (e : X =ᶠ[𝓝 x] Y) : vectorDiv X x=vectorDiv Y x := by
  apply Finset.sum_congr rfl; intro i _
  have eq := e.mono fun y h => congrFun h i
  change (fun y => X y i) =ᶠ[𝓝 x] (fun y => Y y i) at eq
  exact DFunLike.congr_fun eq.fderiv_eq _

private theorem flux_constant (f : V → V) {u v o : V} (reg : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ 2 f x)
    (push : ∀ᶠ x in 𝓝 o,fderiv ℝ f x u=v) {p : V → ℝ} (bal : pressureBalances (pullMetric f) p o) :
    ∃ b : ℝ,∀ᶠ x in 𝓝 o,vectorDiv (fun y => (pullMetric f y).mulVec u) x=b := by
  have law := (reg.mono fun _ h => h.differentiableAt (by norm_num)).and push
  have slope := forceSlope_germ (constantTranslation u) (constantTranslation v) f reg.self_of_nhds
    (by simpa only [constantTranslation_field] using law) bal
  refine ⟨forceSlope f (constantTranslation u) o,?_⟩
  filter_upwards [reg,slope] with x hx hs
  have test := killing_flux_div (pullMetric f) (constantTranslation u) (pullMetric_diff f hx)
    (Filter.Eventually.of_forall fun z i j => pullMetric_symmetric f z i j)
  rw [show killingFlux (pullMetric f) (constantTranslation u)=(fun y => (pullMetric f y).mulVec u) by funext y; simp [killingFlux,constantTranslation_field]] at test
  exact (by simpa only [killingFlux,constantTranslation_field,forceSlope] using test :
    vectorDiv (fun y => (pullMetric f y).mulVec u) x=forceSlope f (constantTranslation u) x) |>.trans hs

/-- Both column-divergence laws in the material Cartesian coordinates of an
actual incompressible placement, including the adjugate column obtained by Piola pullback. -/
theorem translation_column_pressures (c : Chart) (inc : incompressible c) (u v : V)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v) :
    let C := pullMetric (placed c)
    ∃ p : V → ℝ,∃ P Q : ℝ,pressureBalances C p c.base.coords ∧
      ∀ᶠ x in 𝓝 c.base.coords,vectorDiv (fun y => (C y).mulVec u) x=P ∧
        vectorDiv (fun y => (C y).adjugate.mulVec u) x=Q := by
  let f := placed c; let g := inverseCoord c; let o := c.base.coords
  have so : o∈c.source := c.hasBase
  have to' := c.mapsTo o so
  have back (x) (hx : x∈c.source) : g (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have forth (y) (hy : y∈c.target) : f (g y)=y := congrArg Current.coords (c.rightInv _ hy)
  have sm (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have im (y) (hy : y∈c.target) : ContDiffAt ℝ 2 g y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)
  have left (x) (hx : x∈c.source) : jac g (f x)*jac f x=1 := jac_mul_of_inverse_germ g f
    ((im _ (c.mapsTo _ hx)).differentiableAt (by norm_num)) ((sm x hx).differentiableAt (by norm_num))
    (Filter.mem_of_superset (c.openSource.mem_nhds hx) back)
  have pback : Tendsto g (𝓝 (f o)) (𝓝 o) := by
    have h : Tendsto g (𝓝 (f o)) (𝓝 (g (f o))) := (im _ to').continuousAt.tendsto
    rwa [back o so] at h
  have pfor : Tendsto f (𝓝 o) (𝓝 (f o)) := (sm o so).continuousAt.tendsto
  have ipush : ∀ᶠ y in 𝓝 (f o), fderiv ℝ g y v=u := by
    filter_upwards [c.openTarget.mem_nhds to',pback.eventually push] with y hy h
    have e := left (g y) (c.inverseMapsTo _ hy); rw [forth y hy] at e
    rw [← mat_action,← h,← mat_action,mulVec_mulVec,e,one_mulVec]
  obtain ⟨p,q,hp,hq⟩ := metric_pressures_of_incompressible c inc
  obtain ⟨P,cp⟩ := flux_constant f (Filter.mem_of_superset (c.openSource.mem_nhds so) (fun x hx => sm x hx)) push hp
  obtain ⟨Q,cq⟩ := flux_constant g (Filter.mem_of_superset (c.openTarget.mem_nhds to') (fun y hy => im y hy)) ipush hq
  obtain ⟨N,on,mark,_,vol⟩ := inc.1
  let X := fun y => (pullMetric g y).mulVec v
  have eq : piolaFlux f X =ᶠ[𝓝 o] fun y => (pullMetric f y).adjugate.mulVec u := by
    filter_upwards [c.openSource.mem_nhds so,on.mem_nhds mark,pfor.eventually ipush] with x hx hn h
    let J := jac f x; let G := jac g (f x)
    have d : J.det=1 := vol x hn
    have inv : G=J.adjugate := forward_eq_adjugate (left x hx) d
    have dir : G.mulVec v=u := (mat_action g (f x) v).trans h
    change (chartJac f x).adjugate.mulVec (((chartJac g (f x)).transpose*chartJac g (f x)).mulVec v)=((chartJac f x).transpose*chartJac f x).adjugate.mulVec u
    have hg : chartJac g (f x)=G := chartJac_eq ((im _ (c.mapsTo _ hx)).differentiableAt (by norm_num))
    rw [chartJac_eq ((sm x hx).differentiableAt (by norm_num)),hg]
    change J.adjugate.mulVec ((G.transpose*G).mulVec v)=(J.transpose*J).adjugate.mulVec u
    rw [← mulVec_mulVec,dir,inv,mulVec_mulVec,adjugate_mul_distrib,adjugate_transpose]
  refine ⟨p,P,Q,hp,?_⟩
  filter_upwards [cp,eventually_eventually_nhds.mpr eq,c.openSource.mem_nhds so,on.mem_nhds mark,pfor.eventually cq] with x h e hx hn k
  have dX : DifferentiableAt ℝ X (f x) := by
    apply differentiableAt_pi.mpr; intro i
    change DifferentiableAt ℝ (fun z => ∑ j,pullMetric g z i j*v j) (f x)
    apply DifferentiableAt.sum; intro j _
    exact (pullMetric_diff g (im _ (c.mapsTo _ hx)) i j).mul_const _
  refine ⟨h,?_⟩
  rw [← div_congr e,piola_divergence (sm _ hx) dX,chartJac_eq ((sm _ hx).differentiableAt (by norm_num)),
    show (jac f x).det=1 from vol x hn,one_mul]
  exact k

end
end Ericksen.Tilt
