import Ericksen.PoleChartPairings
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Integrate a closed analytic pair along two prescribed physical axes,
keeping joint analyticity in the remaining coordinate. -/
theorem pole_pair_primitive {p : V} {A B : V → ℝ} {n i j : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (a : AnalyticAt ℝ A p) (b : AnalyticAt ℝ B p) (closed : pd j A =ᶠ[𝓝 p] pd i B) :
    ∃ Z : V → ℝ,AnalyticAt ℝ Z p ∧ pd i Z =ᶠ[𝓝 p] A ∧ pd j Z =ᶠ[𝓝 p] B := by
  let S:=poleAxes n i j
  let R : V →L[ℝ] V := ContinuousLinearMap.pi (![ContinuousLinearMap.proj n,ContinuousLinearMap.proj i,
    ContinuousLinearMap.proj j] : Fin 3 → V →L[ℝ] ℝ)
  have inv (y) : S (R y)=y:=pole_axes_expand n i j ij ni nj y
  have pull (D : V →L[ℝ] V) {F : V → ℝ} {y : V} (reg : AnalyticAt ℝ F (D y)) (k m : Fin 3)
      (eq : D (basisVector k)=basisVector m) : pd k (F ∘ D) y=pd m F (D y) := by
    unfold pd;rw [fderiv_comp y reg.differentiableAt D.differentiableAt,D.fderiv,ContinuousLinearMap.comp_apply,eq]
  have src : S (basisVector 1)=basisVector i ∧ S (basisVector 2)=basisVector j := by
    simp [S,poleAxes,ContinuousLinearMap.smulRight_apply,basisVector]
  have tgt : R (basisVector i)=basisVector 1 ∧ R (basisVector j)=basisVector 2 := by
    constructor <;> funext k <;> fin_cases k <;> simp [R,basisVector,ni,nj,ij,ij.symm]
  have lim : Tendsto S (𝓝 (R p)) (𝓝 p) := by simpa only [inv] using S.continuous.continuousAt (x:=R p) |>.tendsto
  have aa := (show AnalyticAt ℝ A (S (R p)) by rw [inv];exact a).comp (S.analyticAt _)
  have ab := (show AnalyticAt ℝ B (S (R p)) by rw [inv];exact b).comp (S.analyticAt _)
  obtain ⟨w,aw,dx,dz⟩ := analytic_pair_primitive aa ab (by
    filter_upwards [lim.eventually (closed.and (a.eventually_analyticAt.and b.eventually_analyticAt))] with y row
    rw [pull S row.2.1 2 j src.2,pull S row.2.2 1 i src.1,row.1])
  refine ⟨w ∘ R,aw.comp (R.analyticAt _),?_,?_⟩
  · filter_upwards [R.continuous.continuousAt.tendsto.eventually (dx.and aw.eventually_analyticAt)] with y row
    simpa only [Function.comp_apply,inv] using (pull R row.2 i 1 tgt.1).trans row.1
  · filter_upwards [R.continuous.continuousAt.tendsto.eventually (dz.and aw.eventually_analyticAt)] with y row
    simpa only [Function.comp_apply,inv] using (pull R row.2 j 2 tgt.2).trans row.1

/-- Both principal Codazzi readings give ordinary derivatives of the
principal shape eigenvalues at an arbitrary normal label. -/
theorem pole_principal_codazzi {L : Fin 3 → V → ℝ} {t y : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ k,k≠n → t k≠0)
    (co : netLeafCodazziRate L t n i j j y=netLeafCodazziRate L t n j i j y) :
    pd i (netShapeRate L n j) y=pd i (L j) y*(netShapeRate L n i y-netShapeRate L n j y) := by
  simp [netLeafCodazziRate,net_leaf_gamma_eq nz,ni.symm,nj.symm,netLeg,netSlope,ij,ij.symm,net_log_offdiag] at co
  rw [net_pd_from_frame L i (netShapeRate L n j),net_pd_from_frame L i (L j),co];ring

/-- Shape-weighted derivatives of each developing coordinate are an exact
leaf one-form. Its primitive exists jointly on the physical moving chart. -/
theorem pole_shape_primitive {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) (k : Fin 2) :
    let q:=poleCoordinate K k.succ
    ∃ P : V → ℝ,AnalyticAt ℝ P p ∧ pd i P =ᶠ[𝓝 p] (fun y=>netShapeRate L n i y*pd i q y) ∧
      pd j P =ᶠ[𝓝 p] (fun y=>netShapeRate L n j y*pd j q y) := by
  intro q
  have aq : AnalyticAt ℝ q p:=((ContinuousLinearMap.proj k.succ : V →L[ℝ] ℝ).analyticAt _).comp chart.2.2.1
  have rate (m) : AnalyticAt ℝ (netShapeRate L n m) p := by
    unfold netShapeRate;rw [funext (netD_eq L n (L m))]
    exact (phys.1 n).neg.rexp'.mul (null_partial_analytic (phys.1 m) n)
  have nz (m) (nm : m≠n) : d m-d n≠0 := sub_ne_zero.mpr (inj.ne nm)
  apply pole_pair_primitive ij ni nj ((rate i).mul (null_partial_analytic aq i)) ((rate j).mul (null_partial_analytic aq j))
  filter_upwards [pole_forward_mixed ij ni nj phys.1 chart,phys.2.2,aq.eventually_analyticAt,
    (rate i).eventually_analyticAt,(rate j).eventually_analyticAt] with y mix data a ai aj
  have co:=data.2.2.2.2.2.1
  have di:=pole_principal_codazzi ij ni nj nz (co j nj.symm)
  have dj:=pole_principal_codazzi ij.symm nj ni nz (co i ni.symm).symm
  change pd j (fun z=>netShapeRate L n i z*pd i q z) y=pd i (fun z=>netShapeRate L n j z*pd j q z) y
  rw [(null_partial_rules ai.differentiableAt (null_partial_analytic a i).differentiableAt j).2.2,
    (null_partial_rules aj.differentiableAt (null_partial_analytic a j).differentiableAt i).2.2,
    pd_commute a.contDiffAt i j,di,dj,show pd j (pd i q) y=_ from mix k];ring
end
end Ericksen.OneTwist
