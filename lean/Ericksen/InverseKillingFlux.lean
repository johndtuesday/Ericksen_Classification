import Ericksen.ZeroSlopeCylinder
import Ericksen.DevelopedPatch

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

theorem vector_div_of_germ {X Y : V → V} {x : V} (e : X =ᶠ[𝓝 x] Y) : vectorDiv X x=vectorDiv Y x := by
  apply Finset.sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (e.fun_comp (fun z : V => z i)).fderiv_eq _

/-- The target current determined by the inverse metric pulls back to the
adjugate of the material metric acting on the actual source Killing field. -/
theorem inverse_killing_piola (c : Chart) (iso : isochoric c) (g h : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    piolaFlux (placed c) (killingFlux (pullMetric (inverseCoord c)) h) =ᶠ[𝓝 c.base.coords]
      killingFlux (fun x => (pullMetric (placed c) x).adjugate) g := by
  let f := placed c
  let u := inverseCoord c
  obtain ⟨N,on,mark,_,vol⟩ := iso
  filter_upwards [c.openSource.mem_nhds c.hasBase,on.mem_nhds mark,push] with x hx hn dir
  have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have du : DifferentiableAt ℝ u (f x) :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo _ hx))).differentiableAt (by simp)
  have left : jac u (f x)*jac f x=1 := jac_mul_of_inverse_germ u f du df
    (Filter.mem_of_superset (c.openSource.mem_nhds hx) (fun y hy => congrArg Material.coords (c.leftInv _ hy)))
  have inv := forward_eq_adjugate left (show (jac f x).det=1 from vol x hn)
  have back : (jac u (f x)).mulVec (h.field (f x))=g.field x := by
    rw [←dir,←mat_action,mulVec_mulVec,left,one_mulVec]
  change (chartJac f x).adjugate.mulVec (((chartJac u (f x)).transpose*chartJac u (f x)).mulVec _)=
    ((chartJac f x).transpose*chartJac f x).adjugate.mulVec _
  rw [chartJac_eq df,chartJac_eq du,←mulVec_mulVec,back,inv,mulVec_mulVec,adjugate_mul_distrib,adjugate_transpose]

/-- The physical inverse Killing current has constant divergence at the
actual placed mark whenever the forward differential intertwines the two motions. -/
theorem inverse_killing_divergence_germ (c : Chart) (inc : incompressible c) (g h : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),
      DifferentiableAt ℝ (killingFlux (pullMetric (inverseCoord c)) h) y ∧
      vectorDiv (killingFlux (pullMetric (inverseCoord c)) h) y=
        forceSlope (inverseCoord c) h (placed c c.base.coords) := by
  let u := inverseCoord c
  have target : ∀ᶠ y in 𝓝 (placed c c.base.coords), y∈c.target := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have reg (y) (hy : y∈c.target) : ContDiffAt ℝ 2 u y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)
  obtain ⟨_,_,_,bal⟩ := metric_pressures_of_incompressible c inc
  have law := inverse_push_germ c g h push
  have fixed := forceSlope_germ h g u (reg _ (c.mapsTo _ c.hasBase))
    ((target.mono fun y hy => (reg y hy).differentiableAt (by norm_num)).and law) bal
  filter_upwards [target,fixed] with y hy eq
  have entries := pullMetric_diff u (reg _ hy)
  have field : DifferentiableAt ℝ h.field y := by
    change DifferentiableAt ℝ (fun z : V => (0:ℝ) • z+h.rotation z+h.translation) y
    simp
  refine ⟨differentiableAt_pi.mpr (fun i => ?_),?_⟩
  · change DifferentiableAt ℝ (fun z => ∑ j, pullMetric u z i j*h.field z j) y
    exact DifferentiableAt.sum fun j _ => (entries i j).mul (differentiableAt_pi.mp field j)
  · exact (killing_flux_div (pullMetric u) h entries
      (Filter.Eventually.of_forall fun z i j => pullMetric_symmetric u z i j)).trans eq

/-- Transport the inverse slope to positive-radius material parameters in one
change of variables. The remaining polar determinant is the signed density r. -/
theorem inverse_polar_divergence_germ {c : Chart} {q : V} (inc : incompressible c)
    (mark : F3.source q=c.base.coords) (g h : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    ∀ᶠ p in 𝓝 q,vectorDiv (piolaFlux F3.source (killingFlux (fun x => (pullMetric (placed c) x).adjugate) g)) p =
      p 0*forceSlope (inverseCoord c) h (placed c c.base.coords) := by
  let f := placed c
  let X := killingFlux (pullMetric (inverseCoord c)) h
  have ct : Tendsto F3.source (𝓝 q) (𝓝 c.base.coords) := mark ▸ (F3.source_smooth q).continuousAt.tendsto
  have src := ct.eventually (c.openSource.mem_nhds c.hasBase)
  have sm (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have placedCt := (sm _ c.hasBase).continuousAt.tendsto.comp ct
  have pull := ct.eventually (inverse_killing_piola c inc.1 g h push)
  have agree : piolaFlux (f ∘ F3.source) X =ᶠ[𝓝 q]
      piolaFlux F3.source (killingFlux (fun x => (pullMetric f x).adjugate) g) := by
    filter_upwards [src,pull] with p hs eq
    have f' := (sm _ hs).differentiableAt (by norm_num)
    have c' := (F3.source_smooth p).differentiableAt le_rfl
    change (chartJac (f ∘ F3.source) p).adjugate.mulVec _= (chartJac F3.source p).adjugate.mulVec _
    rw [chartJac_eq (f'.comp p c'),jac_comp _ _ _ f' c',adjugate_mul_distrib,←mulVec_mulVec,←chartJac_eq c',←chartJac_eq f']
    exact congrArg ((chartJac F3.source p).adjugate.mulVec) eq
  obtain ⟨N,on,base,_,vol⟩ := inc.1
  filter_upwards [src,ct.eventually (on.mem_nhds base),agree.eventuallyEq_nhds,
    placedCt.eventually (inverse_killing_divergence_germ c inc g h push)] with p hs hn eq read
  have df := (sm _ hs).differentiableAt (by norm_num)
  have ds := (F3.source_smooth p).differentiableAt le_rfl
  have reg := (sm _ hs).comp p (cylinder_smooth p)
  have det : (chartJac (f ∘ F3.source) p).det=p 0 := by
    rw [chartJac_eq (df.comp p ds),jac_comp _ _ _ df ds,det_mul,show (jac f (F3.source p)).det=1 from vol _ hn,
      one_mul,F3.source_jac,det_mul,F3.rotation_det]
    simp [F3.scaleColumns,det_fin_three]
  rw [←vector_div_of_germ eq,piola_divergence reg read.1,det,read.2]

end
end Ericksen.Plane.Meridian
