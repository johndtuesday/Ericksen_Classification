import Ericksen.MaterialDirectorAcceleration
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Push the spatial director through the actual inverse deformation
gradient and divide by the simple material stretch at that particle. -/
def materialLevelDirector (c : Chart) (u : V → ℝ) (m : V → V) (y : V) : V :=
  (u (placed c y))⁻¹ • fderiv ℝ (inverseCoord c) (placed c y) (m (placed c y))

/-- B.9 for the actual material field. It is unit, tangent to the
transported levels, and divergence-free, with acceleration coefficient
q - 1/u and twist u² times the spatial twist at the corresponding particle. -/
theorem physical_material_director {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z)
    (volume : ∀ᶠ y in 𝓝 z,(jac (inverseCoord c) y).det=1) :
    let y:=inverseCoord c z
    let U:=u ∘ placed c
    let M:=materialLevelDirector c u m
    let q:=(p (u z)-1)/((u z)⁻¹^2-u z)
    dot (M y) (M y)=1 ∧ fderiv ℝ U y (M y)=0 ∧ vectorDiv M y=0 ∧
      fderiv ℝ M y (M y)=(q-(u z)⁻¹) • invariantGradient U y ∧
      dot (M y) (directorCurl M y)=(u z)^2*dot (m z) (directorCurl m z) := by
  intro y U M q
  obtain ⟨X,hb,mark,sx,_,sy,_,sa,_,_,_,_,flow⟩:=physical_level_developments patch
  let b : V:=![0,0,u z]
  let f:=inverseCoord c
  let Y:=f ∘ X
  let A:=fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t)
  obtain ⟨hz,su,sm,_,meas⟩:=patch
  have undo (v : V) (hv : v∈c.target) : placed c (f v)=v := congrArg Current.coords (c.rightInv _ hv)
  have py : placed c y=z := undo _ hz
  have by0 : Y b=y := congrArg f mark
  have sxlim : Tendsto X (𝓝 b) (𝓝 z) := mark ▸ sx.continuousAt.tendsto
  have back (v : V) (hv : v∈c.target) : ContDiffAt ℝ ∞ f v := c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hv)
  have forward : ContDiffAt ℝ ∞ (placed c) y := c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ hz))
  have dU : ContDiffAt ℝ ∞ U y := (py.symm ▸ su : ContDiffAt ℝ ∞ u (placed c y)).comp _ forward
  have ps := meas.self_of_nhds.1
  have positive : u (placed c y)≠0 := py.symm ▸ ps.ne'
  have sM : ContDiffAt ℝ ∞ M y :=
    (dU.inv positive).smul ((((py.symm ▸ back z hz : ContDiffAt ℝ ∞ f (placed c y)).fderiv_right (by simp)).comp y forward).clm_apply
      ((py.symm ▸ sm : ContDiffAt ℝ ∞ m (placed c y)).comp y forward))
  have dual {v : V} (hv : v∈c.target) (p0 : u v≠0) (unit : dot (m v) (m v)=1)
      (strain : spatialB c v=axialTensor (u v) ((u v)⁻¹^2-u v) (m v)) (h : V) :
      dot (M (f v)) (fderiv ℝ f v h)=u v*dot (m v) h := by
    change dot ((u (placed c (f v)))⁻¹ • fderiv ℝ f (placed c (f v)) (m (placed c (f v)))) _=_
    rw [undo v hv]
    have e := physical_inverse_director_metric c hv p0 unit strain (m v) h
    change dotProduct ((u v)⁻¹ • _) _=_
    rw [smul_dotProduct];change (u v)⁻¹*dot _ _=_;rw [e,unit];field_simp [p0];ring
  have norm : ∀ᶠ v in 𝓝 y,dot (M v) (M v)=1 := by
    have lim : Tendsto (placed c) (𝓝 y) (𝓝 z) := py ▸ forward.continuousAt.tendsto
    filter_upwards [lim.eventually meas,c.openSource.mem_nhds (c.inverseMapsTo _ hz)] with v h hv
    have hit : f (placed c v)=v := congrArg Material.coords (c.leftInv _ hv)
    let a:=placed c v
    have e:=dual (v:=placed c v) (c.mapsTo _ hv) h.1.ne' h.2.2.1 h.2.2.2.2.1 (m a)
    change dot (M (f (placed c v))) (fderiv ℝ f a (m a))=u a*dot (m a) (m a) at e
    rw [hit] at e
    change dotProduct (M v) ((u a)⁻¹ • fderiv ℝ f a (m a))=1
    rw [dotProduct_smul];change (u a)⁻¹*dot _ _=1
    rw [e,show dot (m a) (m a)=1 from h.2.2.1];simp [h.1.ne',a]
  have readings : ∀ᶠ t in 𝓝 b,
      U (Y t)=t 2 ∧ (jac Y t).det=1 ∧ M (Y t)=(t 2)⁻¹ • pd 0 Y t ∧
      dot (M (Y t)) (pd 0 Y t)=t 2 ∧ dot (M (Y t)) (pd 1 Y t)=0 ∧ dot (M (Y t)) (pd 2 Y t)=t 2*A t := by
    filter_upwards [flow,sxlim.eventually volume,sxlim.eventually meas,sxlim.eventually (c.openTarget.mem_nhds hz),
      (sx.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with t h vol r ht st
    have df:=(back _ ht).differentiableAt (by decide)
    have dx:=st.differentiableAt (by decide)
    have col (i : Fin 3) : pd i Y t=fderiv ℝ f (X t) (pd i (X : V → V) t) := by
      unfold pd;rw [show Y=f ∘ X from rfl,fderiv_comp t df dx,ContinuousLinearMap.comp_apply]
    have cov (i : Fin 3) : dot (M (Y t)) (pd i Y t)=t 2*dot (m (X t)) (pd i (X : V → V) t) := by
      rw [col,←h.1];exact dual ht r.1.ne' r.2.2.1 r.2.2.2.2.1 _
    have mw:=(director_frame_metric r.2.2.1 r.2.2.2.1).1
    refine ⟨(congrArg u (undo _ ht)).trans h.1,?_,?_,?_,?_,?_⟩
    · rw [show Y=f ∘ X from rfl,jac_comp _ _ _ df dx,det_mul,show (jac f (X t)).det=1 from vol,h.2.2.2.1,one_mul]
    · change (u (placed c (f (X t))))⁻¹ • fderiv ℝ f (placed c (f (X t))) (m (placed c (f (X t))))=_
      rw [undo _ ht,h.1,col,h.2.1]
    · rw [cov,h.2.1,r.2.2.1,mul_one]
    · rw [cov,h.2.2.1,mw,mul_zero]
    · rw [cov];change _=t 2*dot (pd 0 (X : V → V) t) _;rw [h.2.1]
  have hy:=readings.self_of_nhds
  have dy : DifferentiableAt ℝ M (Y b) := by0.symm ▸ sM.differentiableAt (by decide)
  have duf : DifferentiableAt ℝ U (Y b) := by0.symm ▸ dU.differentiableAt (by decide)
  have work:=readings.mono fun _ h=>h.2.2.2
  have twist:=material_director_twist (Y:=Y) (t:=b) (A:=A) (sy.of_le (by decide)) dy (sa.differentiableAt (by decide)) hy.2.1 work
  have divergence:=material_director_divergence (Y:=Y) (t:=b) (sy.of_le (by decide)) dy (readings.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
  have nonzero : b 2≠0 := ps.ne'
  have first : pd 0 Y b=b 2 • M (Y b) := by rw [hy.2.2.1,smul_smul,mul_inv_cancel₀ nonzero,one_smul]
  have acc:=material_director_acceleration (Y:=Y) (t:=b) (A:=A) (sy.of_le (by decide)) dy duf (sa.differentiableAt (by decide)) (hy.2.1 ▸ one_ne_zero) nonzero
    (by0.symm ▸ norm) (readings.mono fun _ h=>h.1) first work
  have tangent : fderiv ℝ U (Y b) (M (Y b))=0 := by
    have e:=pd_congr (f:=U ∘ Y) (g:=fun t : V=>t 2) (readings.mono fun _ h=>h.1) 0
    change fderiv ℝ (U ∘ Y) b (basisVector 0)=_ at e
    rw [fderiv_comp b duf (sy.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,show fderiv ℝ Y b (basisVector 0)=_ from first,map_smul] at e
    have rhs := level_profile_tangent id b (by decide : (0:Fin 3)≠2)
    change b 2*fderiv ℝ U (Y b) (M (Y b))=pd 0 (fun t : V=>t 2) b at e
    rw [show pd 0 (fun t : V=>t 2) b=0 from rhs] at e
    exact (mul_eq_zero.mp e).resolve_left nonzero
  have h:=flow.self_of_nhds
  rw [by0] at acc tangent divergence twist
  have a0 : pd 0 A b=q := h.2.2.2.2.1
  have a1 : pd 1 A b=dot (m z) (directorCurl m z) := (show pd 1 A b=dot (m (X b)) (directorCurl m (X b)) from h.2.2.2.2.2).trans (by rw [mark])
  rw [a0] at acc;rw [a1] at twist
  exact ⟨norm.self_of_nhds,tangent,divergence,acc,twist⟩
end
end Ericksen.Variable
