import Ericksen.InwardPolynomialFlow
import Ericksen.InwardAnalyticStrip

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric

/-- The domain where a scaled radius still denotes a physical positive radius. -/
def positiveScaledSector : Set (ℝ×ℝ) := {q | 0<q.1}

theorem scaled_sector_open : IsOpen positiveScaledSector := isOpen_lt continuous_const continuous_fst

theorem scaled_radius_tendsto : Tendsto Prod.fst (𝓝[positiveScaledSector] 0) (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Analytic identities valid on the positive-radius half of a neighborhood
extend across the axis as identities of analytic normalized data. -/
theorem inward_analytic_identity {f g : ℝ×ℝ → E} (af : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0)
    (same : f =ᶠ[𝓝[positiveScaledSector] 0] g) : f =ᶠ[𝓝 0] g := by
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and
    (ag.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp same)))
  let q : ℝ×ℝ := (d/2,0)
  have mem : q∈ball 0 d := by
    change max (dist (d/2) 0) (dist (0:ℝ) 0)<d
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity),dist_self,max_lt_iff]; constructor <;> linarith
  have hp : q∈positiveScaledSector := by change 0<d/2; positivity
  have germ : f =ᶠ[𝓝 q] g := by
    filter_upwards [isOpen_ball.mem_nhds mem,scaled_sector_open.mem_nhds hp] with t ht pos
    exact (inside ht).2.2 pos
  have all := (show AnalyticOnNhd ℝ f (ball 0 d) from fun _ ht => (inside ht).1).eqOn_of_preconnected_of_eventuallyEq
    (fun _ ht => (inside ht).2.1) (convex_ball (0:ℝ×ℝ) d).isPreconnected mem germ
  filter_upwards [ball_mem_nhds (0:ℝ×ℝ) dp] with t ht
  exact all ht

/-- Analyticity of the candidate and the axial equation turn a separate germ
on each slice into equality on an open positive half-neighborhood in (r,s). -/
theorem scaled_sector_agreement {P : ℝ×ℝ → E} (reg : AnalyticAt ℝ P 0) {j : ℝ} {z : ℝ → ℝ → E}
    {Z : E → E} (az : ∀ x,AnalyticAt ℝ Z x)
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • Z (z i r)) i)
    (germ : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ s in 𝓝 (0:ℝ),P (r,s)=z (j+r*s) r) :
    P =ᶠ[𝓝[positiveScaledSector] 0] fun q => z (j+q.1*q.2) q.1 := by
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp reg.eventually_analyticAt
  have tail := scaled_radius_tendsto.eventually (ax.and germ)
  filter_upwards [tail,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ×ℝ) dp),self_mem_nhdsWithin] with q data ht pos
  obtain ⟨r,s⟩ := q
  have pr : 0<r := pos
  have bd : |r|<δ ∧ |s|<δ := by simpa only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff] using ht
  have ana (v : ℝ) (hv : v∈Ioo (-δ) δ) : AnalyticAt ℝ (fun t : ℝ => P (r,t)) v := by
    have point : (r,v)∈ball (0:ℝ×ℝ) δ := by
      simpa only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using max_lt bd.1 (abs_lt.mpr hv)
    exact (inside point).comp (f:=fun t : ℝ => (r,t)) (analyticAt_const.prod analyticAt_id)
  have extn := trial_orbit_continuation isOpen_Ioo isPreconnected_Ioo (show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,dp⟩)
    az (f:=fun v => z (j+r*v) r) (g:=fun v => P (r,v))
    (fun v _ => by simpa only [Function.comp_def,id_eq,mul_one,smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using
      (data.1 (j+r*v)).scomp v (((hasDerivAt_id v).const_mul r).const_add j))
    ana
    (data.2.mono fun _ h => h.symm)
  exact (extn (abs_lt.mp bd.2)).symm

/-- Genuine two-sided scaled equations, as germs at (0,0), for an analytic
candidate agreeing on the positive sector with the two physical ODEs. -/
theorem scaled_meridian_identities {P : ℝ×ℝ → E} (reg : AnalyticAt ℝ P 0) {j : ℝ} {z : ℝ → ℝ → E}
    {R Z : E → E} (ar : AnalyticAt ℝ R (P 0)) (az : AnalyticAt ℝ Z (P 0))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • R (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • Z (z i r)) i)
    (same : P =ᶠ[𝓝[positiveScaledSector] 0] fun q => z (j+q.1*q.2) q.1) :
    ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ P q (q.1,-q.2)=R (P q) ∧ fderiv ℝ P q (0,1)=Z (P q) := by
  have localGerm : ∀ᶠ q in 𝓝[positiveScaledSector] (0:ℝ×ℝ),P =ᶠ[𝓝 q] fun v => z (j+v.1*v.2) v.1 := by
    filter_upwards [(eventually_nhdsWithin_iff.mp same).eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q h hp
    filter_upwards [h,scaled_sector_open.mem_nhds hp] with v hv pos
    exact hv pos
  have identities : ∀ᶠ q in 𝓝[positiveScaledSector] (0:ℝ×ℝ),fderiv ℝ P q (q.1,-q.2)=R (P q) ∧ fderiv ℝ P q (0,1)=Z (P q) := by
    filter_upwards [localGerm,reg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q eq an pos
    obtain ⟨r,s⟩ := q
    have pr : 0<r := pos
    have base := eq.self_of_nhds
    change P (r,s)=z (j+r*s) r at base
    rw [base]
    constructor
    · let path := fun v : ℝ => (r*v,s/v)
      have deriv : HasDerivAt path (r,-s) 1 := by
        simpa [path] using (((hasDerivAt_id 1).const_mul r).prodMk ((hasDerivAt_const (1:ℝ) s).div (hasDerivAt_id 1) one_ne_zero))
      have mark : path 1=(r,s) := by simp [path]
      have diff := (an.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 deriv mark.symm)
      have agree : (P ∘ path) =ᶠ[𝓝 1] (fun v => z (j+r*s) (r*v)) := by
        filter_upwards [(show Tendsto path (𝓝 1) (𝓝 (r,s)) from mark ▸ deriv.continuousAt.tendsto).eventually eq,eventually_ne_nhds one_ne_zero] with v hv nz
        simpa only [Function.comp_apply,path,show r*v*(s/v)=r*s by field_simp; ring] using hv
      have dphys := (rad r pr (j+r*s)).scomp_of_eq 1 (show HasDerivAt (fun v : ℝ => r*v) r 1 by simpa using (hasDerivAt_id (1:ℝ)).const_mul r) (by simp)
      exact (diff.congr_of_eventuallyEq agree.symm).unique (by simpa only [smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using dphys)
    · let path := fun v : ℝ => (r,v)
      have dp : HasDerivAt path (0,1) s := (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
      have diff := an.differentiableAt.hasFDerivAt.comp_hasDerivAt s dp
      have agree := dp.continuousAt.tendsto.eventually eq
      have law := (ax r pr (j+r*s)).scomp s (((hasDerivAt_id s).const_mul r).const_add j)
      exact (diff.congr_of_eventuallyEq (agree.mono fun _ h => h.symm)).unique (by
        simpa only [Function.comp_def,id_eq,mul_one,smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using law)
  have analyticDir (v : ℝ×ℝ → ℝ×ℝ) (av : AnalyticAt ℝ v 0) : AnalyticAt ℝ (fun q => fderiv ℝ P q (v q)) 0 :=
    ((ContinuousLinearMap.id ℝ ((ℝ×ℝ) →L[ℝ] E)).analyticAt_bilinear _).comp
      (f:=fun q => (fderiv ℝ P q,v q)) (reg.fderiv.prod av)
  exact (inward_analytic_identity (analyticDir _ (analyticAt_fst.prod analyticAt_snd.neg)) (ar.comp reg)
    (identities.mono fun _ h => h.1)).and (inward_analytic_identity (analyticDir _ analyticAt_const) (az.comp reg)
    (identities.mono fun _ h => h.2))

end
end Ericksen.Plane.CylinderModes
