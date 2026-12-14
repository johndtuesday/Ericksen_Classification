import Ericksen.ProperPoleVelocity
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Normal derivative of a fixed tangent reading. The spatial argument
is held fixed while differentiating the forward chart. -/
theorem pole_normal_reading_derivative {q : V → ℝ} {p : V} (a : AnalyticAt ℝ q p) (n : Fin 3) (v : V) :
    pd n (fun y=>fderiv ℝ q y v) p=fderiv ℝ (pd n q) p v := by
  have j:=commutes_on_scalar (fun _=>basisVector n) (fun _=>v) q p (a.contDiffAt (n:=2))
    (differentiableAt_const _) (differentiableAt_const _)
  have zero : bracket (fun _=>basisVector n) (fun _=>v) p=0 := by simp [bracket]
  rw [zero,map_zero,sub_eq_zero] at j
  exact j

/-- The normal variation of any fixed spatial reading is the normalized
clock speed times the actual developed differential of the coordinate velocity. -/
theorem pole_velocity_spatial_jet {K : PartialHomeomorph V V} {n k : Fin 3} {h : ℝ → ℝ} {p v : V}
    (src : p∈K.source) (fw : AnalyticAt ℝ (K : V → V) p) (back : AnalyticAt ℝ K.symm (K p))
    (ah : AnalyticAt ℝ h (p n)) (nh : h (p n)≠0) (hv : v n=0) :
    let q:=fun z : V=>K z k
    pd n (fun y=>fderiv ℝ q y v) p=h (p n)*
      fderiv ℝ (properMaterialVelocity n h K k) (K p) (fderiv ℝ (K : V → V) p v) := by
  intro q
  have aq : AnalyticAt ℝ q p:=((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp fw
  have ap:=null_partial_analytic aq n
  have reg:=ap.div (ah.comp (f:=(ContinuousLinearMap.proj n : V →L[ℝ] ℝ)) ((ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt p)) nh
  rw [pole_normal_reading_derivative aq]
  have jet:=pole_inverse_scalar_chain src fw back reg.differentiableAt v
  change fderiv ℝ (properMaterialVelocity n h K k) _ _=_ at jet
  rw [jet]
  change _=h (p n)*fderiv ℝ (fun z=>pd n q z/h (z n)) p v
  rw [pole_scaled_tangent ah.differentiableAt ap.differentiableAt nh hv]
  field_simp

/-- The normal derivative of the squared principal length in either
spatial label, measured in the original pole metric. -/
theorem pole_length_variation {L : Fin 3 → V → ℝ} {p : V} (n k : Fin 3) (v t : ℝ)
    (reg : AnalyticAt ℝ (L k) p) :
    let H:=fun y=>(netLapse L k y*v)^2/t
    AnalyticAt ℝ H p ∧ pd n H p=2*netLapse L n p*netShapeRate L n k p*H p := by
  let H := netLapse L k
  have a : AnalyticAt ℝ H p := reg.rexp'
  have da : pd n H p=H p*pd n (L k) p := by unfold pd H netLapse;rw [reg.differentiableAt.hasFDerivAt.exp.fderiv];rfl
  have av : DifferentiableAt ℝ (fun y=>H y*v) p := a.differentiableAt.mul_const v
  let D := fun y=>H y*v
  have sq : DifferentiableAt ℝ (fun y=>D y*D y) p := av.mul av
  have zero (z : ℝ) : pd n (fun _ : V=>z) p=0 := by simp [pd]
  refine ⟨?_,?_⟩
  · simp only [div_eq_mul_inv];exact ((a.mul analyticAt_const).pow 2).mul analyticAt_const
  have d : pd n D p=pd n H p*v := by
    rw [show pd n D p=_ from (null_partial_rules a.differentiableAt (g:=fun _=>v) (differentiableAt_const _) n).2.2,zero];ring
  simp only [div_eq_mul_inv,pow_two]
  rw [(null_partial_rules sq (g:=fun _=>t⁻¹) (differentiableAt_const _) n).2.2,zero,
    (null_partial_rules av av n).2.2,d,da,net_pd_from_frame L n (L k)]
  dsimp only [D,H,netShapeRate];ring

/-- Differentiating the signed flat metric at fixed principal labels gives
the full symmetric velocity strain, as a quadratic form on every leaf
tangent. The right side uses the actual physical principal shape rates. -/
theorem centered_pole_strain {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ y in 𝓝 p,∀ v : V,v n=0 →
      let w:=fderiv ℝ (K : V → V) y v
      e*w 1*fderiv ℝ (properMaterialVelocity n h K 1) (K y) w+
        f*w 2*fderiv ℝ (properMaterialVelocity n h K 2) (K y) w =
        K y 1*(netShapeRate L n i y*((netLapse L i y*v i)^2/t i)+netShapeRate L n j y*((netLapse L j y*v j)^2/t j)) := by
  obtain ⟨placed,src,fw,back,_,_,_,_,ah,_,time,rows⟩:=chart
  filter_upwards [K.open_source.mem_nhds src,fw.eventually_analyticAt,fw.continuousAt.tendsto.eventually back.eventually_analyticAt,
    ((continuous_apply n).continuousAt (x:=p)).tendsto.eventually (ah.eventually_analyticAt.and time),
    eventually_eventually_nhds.mpr rows,eventually_all.mpr (fun k=>(phys.1 k).eventually_analyticAt)] with y source forward inverse clock near reg
  intro v hv w
  let q (k : Fin 3) :=fun z : V=>K z k
  let J (k : Fin 3) :=fun z=>fderiv ℝ (q k) z v
  let A (k : Fin 3) :=fun z=>(netLapse L k z*v k)^2/t k
  have ar (k) : AnalyticAt ℝ (J k) y := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp
    (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp forward).fderiv
  have col {z} (az : AnalyticAt ℝ (K : V → V) z) (k) : fderiv ℝ (K : V → V) z v k=J k z := by
    dsimp [J,q];rw [(hasFDerivAt_pi'.mp az.differentiableAt.hasFDerivAt k).fderiv];rfl
  have eq : (fun z=>A i z+A j z) =ᶠ[𝓝 y] (fun z=>e*J 1 z^2+f*J 2 z^2) := by
    filter_upwards [near,forward.eventually_analyticAt] with z hz az
    exact ((hz.2.2.2.2 v hv).2).trans (by rw [col az,col az])
  have dn (k) (c : ℝ) : pd n (fun z=>c*J k z^2) y=2*c*J k y*pd n (J k) y := by
    simp only [pow_two]
    rw [(null_partial_rules (f:=fun _=>c) (differentiableAt_const _) ((ar k).differentiableAt.mul (ar k).differentiableAt) n).2.2,
      (null_partial_rules (ar k).differentiableAt (ar k).differentiableAt n).2.2]
    simp [pd];ring
  have len (k) := pole_length_variation n k (v k) (t k) (reg k)
  have jet (k) := pole_velocity_spatial_jet (k:=k) source forward inverse clock.1 clock.2.1.ne' hv
  have diff:=pd_congr eq n
  rw [(null_partial_rules (len i).1.differentiableAt (len j).1.differentiableAt n).1,
    (null_partial_rules (f:=fun z=>e*J 1 z^2) (g:=fun z=>f*J 2 z^2) (analyticAt_const.mul ((ar 1).pow 2)).differentiableAt
      (analyticAt_const.mul ((ar 2).pow 2)).differentiableAt n).1,dn,dn,(len i).2,(len j).2,
    show pd n (J 1) y=_ from jet 1,show pd n (J 2) y=_ from jet 2] at diff
  have h1 : K y 1=netLapse L n y/h (y n) := by rw [placed];rfl
  rw [h1,show w 1=J 1 y from col forward 1,show w 2=J 2 y from col forward 2]
  rw [div_mul_eq_mul_div,eq_div_iff clock.2.1.ne']
  linear_combination -diff/2
end
end Ericksen.OneTwist
