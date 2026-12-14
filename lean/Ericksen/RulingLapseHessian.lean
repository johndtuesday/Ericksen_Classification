import Ericksen.BasedRulingSeedPatch
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- A change of coordinates preserving the clock sends the arclength
coordinate derivative to a horizontal vector in the old chart. -/
theorem ruling_clock_horizontal {P : V→V} {y : V} (sp : DifferentiableAt ℝ P y)
    (clock : ∀ᶠ z in 𝓝 y,P z 0=z 0) : pd 1 P y 0=0 := by
  let pr : V→L[ℝ]ℝ:=ContinuousLinearMap.proj 0
  have d:=pr.hasFDerivAt.comp y sp.hasFDerivAt
  have flat : HasFDerivAt (fun z=>P z 0) pr y:=pr.hasFDerivAt.congr_of_eventuallyEq clock
  exact DFunLike.congr_fun (d.unique flat) (basisVector 1)

/-- Chain rule in the two leaf directions for a reparametrization whose
arclength velocity has vanishing clock component at the given point. -/
theorem ruling_horizontal_chain {f : V→ℝ} {P : V→V} {y : V}
    (sf : DifferentiableAt ℝ f (P y)) (sp : DifferentiableAt ℝ P y) (h : pd 1 P y 0=0) :
    pd 1 (f ∘ P) y=pd 1 P y 1*pd 1 f (P y)+pd 1 P y 2*pd 2 f (P y) := by
  change fderiv ℝ (f ∘ P) y (basisVector 1)=_
  rw [fderiv_comp y sf sp,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (P y) (pd 1 P y)=_
  conv_lhs => rw [ruling_horizontal_components h,map_add,map_smul,map_smul]
  rfl

/-- Vanishing of the two leaf first derivatives and four leaf Hessian
entries at a point implies zero arclength second derivative after any C²
clock-preserving reparametrization, including curved coordinate paths. -/
theorem ruling_horizontal_second_jet {f : V→ℝ} {P : V→V} {y : V}
    (sf : ContDiffAt ℝ 2 f (P y)) (sp : ContDiffAt ℝ 2 P y) (clock : ∀ᶠ z in 𝓝 y,P z 0=z 0)
    (first : ∀ i : Fin 3,i≠0 → pd i f (P y)=0)
    (second : ∀ i j : Fin 3,i≠0 → j≠0 → pd i (pd j f) (P y)=0) :
    pd 1 (pd 1 (f ∘ P)) y=0 := by
  have h:=ruling_clock_horizontal (sp.differentiableAt (by decide)) clock
  have eq : pd 1 (f ∘ P) =ᶠ[𝓝 y] fun z=>pd 1 P z 1*pd 1 f (P z)+pd 1 P z 2*pd 2 f (P z):=by
    filter_upwards [sp.continuousAt.tendsto.eventually (sf.eventually (by decide)),sp.eventually (by decide),
      eventually_eventually_nhds.mpr clock] with z rf rp hz
    exact ruling_horizontal_chain (rf.differentiableAt (by decide)) (rp.differentiableAt (by decide)) (ruling_clock_horizontal (rp.differentiableAt (by decide)) hz)
  have term (i : Fin 3) (hi : i≠0) :
      pd 1 (fun z=>pd 1 P z i*pd i f (P z)) y=0 := by
    let pr : V→L[ℝ]ℝ:=ContinuousLinearMap.proj i
    have df:=(normal_pd_regular (k:=1) sf i).differentiableAt (by decide)
    have dr:=df.comp y (sp.differentiableAt (by decide))
    have dt:=pr.differentiableAt.comp y ((normal_pd_regular (k:=1) sp 1).differentiableAt (by decide))
    have mult:=dt.hasFDerivAt.mul dr.hasFDerivAt
    have van : pd 1 (pd i f ∘ P) y=0:=by rw [ruling_horizontal_chain df (sp.differentiableAt (by decide)) h,second 1 i (by decide) hi,second 2 i (by decide) hi];ring
    change fderiv ℝ (fun z=>pd 1 P z i*pd i f (P z)) y (basisVector 1)=0
    rw [show fderiv ℝ (fun z=>pd 1 P z i*pd i f (P z)) y=_ from mult.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Function.comp_apply,first i hi,zero_smul]
    change _ • fderiv ℝ (pd i f ∘ P) y (basisVector 1)+0=0
    rw [show fderiv ℝ (pd i f ∘ P) y (basisVector 1)=0 from van,smul_zero,zero_add]
  have dif (i : Fin 3) : DifferentiableAt ℝ (fun z=>pd 1 P z i*pd i f (P z)) y:=
    (((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).differentiableAt.comp y ((normal_pd_regular (k:=1) sp 1).differentiableAt (by decide))).mul
      (((normal_pd_regular (k:=1) sf i).differentiableAt (by decide)).comp y (sp.differentiableAt (by decide))))
  change fderiv ℝ (pd 1 (f ∘ P)) y (basisVector 1)=_
  rw [eq.fderiv_eq,show fderiv ℝ (fun z=>pd 1 P z 1*pd 1 f (P z)+pd 1 P z 2*pd 2 f (P z)) y=_ from ((dif 1).hasFDerivAt.add (dif 2).hasFDerivAt).fderiv]
  exact (congrArg₂ (·+·) (term 1 (by decide)) (term 2 (by decide))).trans (add_zero 0)

/-- The first partial of a lapse minus a frozen Euclidean linear reading. -/
theorem ruling_frozen_first {L : V→ℝ} {X : V→V} {z : V} (W : V)
    (sl : DifferentiableAt ℝ L z) (sx : DifferentiableAt ℝ X z) (i : Fin 3) :
    pd i (fun y=>L y-axisForm W (X y)) z=pd i L z-axisForm W (pd i X z) := by
  have d:=sl.hasFDerivAt.sub ((axisForm W).hasFDerivAt.comp z sx.hasFDerivAt)
  exact DFunLike.congr_fun d.fderiv (basisVector i)

/-- The second partial of the same frozen residual; the covector is
held fixed only at the point where the spacing identities are tested. -/
theorem ruling_frozen_second {L : V→ℝ} {X : V→V} {z : V} (W : V)
    (sl : ContDiffAt ℝ 2 L z) (sx : ContDiffAt ℝ 2 X z) (i j : Fin 3) :
    pd i (pd j (fun y=>L y-axisForm W (X y))) z=pd i (pd j L) z-axisForm W (pd i (pd j X) z) := by
  have eq : pd j (fun y=>L y-axisForm W (X y)) =ᶠ[𝓝 z] fun y=>pd j L y-axisForm W (pd j X y):=by
    filter_upwards [sl.eventually (by decide),sx.eventually (by decide)] with y a b
    exact ruling_frozen_first W (a.differentiableAt (by decide)) (b.differentiableAt (by decide)) j
  exact (DFunLike.congr_fun eq.fderiv_eq (basisVector i)).trans (ruling_frozen_first W
    ((normal_pd_regular (k:=1) sl j).differentiableAt (by decide)) ((normal_pd_regular (k:=1) sx j).differentiableAt (by decide)) i)

/-- The first spacing law forces zero second lapse derivative on a
clock-preserving parametrization with straight constant-speed rulings. -/
theorem ruling_lapse_second {L : V→ℝ} {X P N : V→V} {y : V}
    (sl : ContDiffAt ℝ 2 L (P y)) (sx : ContDiffAt ℝ 2 X (P y)) (sp : ContDiffAt ℝ 2 P y)
    (clock : ∀ᶠ z in 𝓝 y,P z 0=z 0) (law : clockSpacingAt X N L (P y))
    (straight : pd 1 (pd 1 (X ∘ P)) y=0) : pd 1 (pd 1 (L ∘ P)) y=0 := by
  obtain ⟨W,_,grad,hess⟩:=law.1
  let f (w : V):=L w-axisForm W (X w)
  have sf : ContDiffAt ℝ 2 f (P y):=sl.sub ((axisForm W).contDiff.contDiffAt.comp _ sx)
  have zero:=ruling_horizontal_second_jet (f:=f) sf sp clock (by
    intro i hi; rw [ruling_frozen_first W (sl.differentiableAt (by decide)) (sx.differentiableAt (by decide)),axisForm_apply,grad i hi,sub_self]) (by
    intro i j hi hj; rw [ruling_frozen_second W sl sx,axisForm_apply,hess i j hi hj,sub_self])
  have read:=ruling_frozen_second W (sl.comp y sp) (sx.comp y sp) 1 1
  rw [straight,map_zero,sub_zero] at read
  exact read.symm.trans zero

end
end Ericksen.Repeated
