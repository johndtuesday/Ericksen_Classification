import Ericksen.PoleMeasuredSpectrum
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- An analytic Cartesian scalar with the indicated spatial Euler weight
on a neighborhood, with time as a parameter. -/
def poleEulerAt (F : V → ℝ) (w : ℝ) (p : V) : Prop :=
  AnalyticAt ℝ F p ∧ ∀ᶠ z in 𝓝 p,fderiv ℝ F z (![0,z 1,z 2] : V)=w*F z

/-- Germ agreement preserves an analytic Euler reading. -/
theorem pole_euler_congr {F G : V → ℝ} {p : V} {w : ℝ} (a : poleEulerAt F w p)
    (eq : F =ᶠ[𝓝 p] G) : poleEulerAt G w p := by
  refine ⟨a.1.congr eq,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr eq,a.2] with z same rate
  change F =ᶠ[𝓝 z] G at same
  rw [←same.fderiv_eq,←same.self_of_nhds];exact rate

/-- Constants have zero spatial weight. -/
theorem pole_euler_const (c : ℝ) (p : V) : poleEulerAt (fun _=>c) 0 p :=
  ⟨analyticAt_const,Filter.Eventually.of_forall fun _=>by simp⟩

/-- Weights add when two analytic Euler readings are multiplied. -/
theorem pole_euler_mul {F G : V → ℝ} {p : V} {s t : ℝ} (a : poleEulerAt F s p) (b : poleEulerAt G t p) :
    poleEulerAt (fun z=>F z*G z) (s+t) p := by
  refine ⟨a.1.mul b.1,?_⟩
  filter_upwards [a.1.eventually_analyticAt,b.1.eventually_analyticAt,a.2,b.2] with z af ag df dg
  change along (fun y=>(![0,y 1,y 2] : V)) _ z=_
  rw [net_rate_mul _ af.differentiableAt ag.differentiableAt]
  change fderiv ℝ F z _*G z+F z*fderiv ℝ G z _=_
  rw [df,dg];ring

/-- The sum of two readings with the same Euler weight keeps that weight. -/
theorem pole_euler_add {F G : V → ℝ} {p : V} {s : ℝ} (a : poleEulerAt F s p) (b : poleEulerAt G s p) :
    poleEulerAt (fun z=>F z+G z) s p := by
  refine ⟨a.1.add b.1,?_⟩
  filter_upwards [a.1.eventually_analyticAt,b.1.eventually_analyticAt,a.2,b.2] with z af ag df dg
  rw [fderiv_add af.differentiableAt ag.differentiableAt,ContinuousLinearMap.add_apply,df,dg,mul_add]

/-- Constant multiples preserve the weight, including the zero multiple. -/
theorem pole_euler_scale {F : V → ℝ} {p : V} {s : ℝ} (c : ℝ) (a : poleEulerAt F s p) :
    poleEulerAt (fun z=>c*F z) s p := by simpa only [zero_add] using pole_euler_mul (pole_euler_const c p) a

/-- The normalized lapse components are actual degree-zero developed scalars,
and each developed principal shape eigenvalue has degree minus one. -/
theorem pole_principal_weights {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) (k : Fin 3) :
    poleEulerAt (poleLapseComponent L n k e h ∘ K.symm) 0 (K p) ∧
    poleEulerAt (netShapeRate L n k ∘ K.symm) (-1) (K p) := by
  obtain ⟨_,src,fw,back,se,_,_,_,ah,_,time,rows⟩:=chart
  have center:=rows.mono fun _ r=>r.2.2.1
  have ne : e≠0 := by intro h;rw [h] at se;norm_num at se
  let H:=fun t=>e*h t
  have aH : AnalyticAt ℝ H (p n):=analyticAt_const.mul ah
  have ar:=pole_lapse_reading_analytic phys.1 n k
  have norm : AnalyticAt ℝ (poleLapseComponent L n k e h) p :=
    ar.div (aH.comp (f:=(ContinuousLinearMap.proj n : V →L[ℝ] ℝ)) ((ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt _))
      (mul_ne_zero ne time.self_of_nhds.1.ne')
  have as : AnalyticAt ℝ (netShapeRate L n k) p := by
    unfold netShapeRate
    simp_rw [funext (netD_eq L n (L k))]
    exact (phys.1 n).neg.rexp'.mul (null_partial_analytic (phys.1 k) n)
  have law : ∀ᶠ y in 𝓝 p,along X (poleLapseComponent L n k e h) y=0*poleLapseComponent L n k e h y := by
    filter_upwards [phys.2.2,ar.eventually_analyticAt,((continuous_apply n).continuousAt (x:=p)).tendsto.eventually
      (aH.eventually_analyticAt.and time)] with y row a ht
    have c:=pole_scaled_tangent (h:=H) ht.1.differentiableAt a.differentiableAt (mul_ne_zero ne ht.2.1.ne') row.2.1
    change fderiv ℝ (fun z=>netLapseForm L n k z/H (z n)) y (X y)=_
    rw [c];change along X (netLapseForm L n k) y/_=_
    rw [(row.2.2.2.2.1 k).1,zero_div,zero_mul]
  constructor
  · simpa only [neg_zero] using pole_transfer_weight src fw back norm center law
  · exact pole_transfer_weight src fw back as center (w:=1)
      (phys.2.2.mono fun y row=>by simpa only [one_mul] using (row.2.2.2.2.1 k).2)

/-- Both measured inverse coframe rows have zero spatial Euler weight in
every component. The proof identifies the actual inverse derivatives with
the normalized principal lapse readings first. -/
theorem pole_inverse_weights {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) (k : Fin 2) :
    poleEulerAt (fun z=>poleInverseRow L K i z k) 0 (K p) ∧ poleEulerAt (fun z=>poleInverseRow L K j z k) 0 (K p) := by
  have w:=fun k=>(pole_principal_weights phys chart k).1
  have rows:=pole_measured_inverse_rows chart
  fin_cases k
  · exact ⟨pole_euler_congr (pole_euler_scale (t i) (w i)) (rows.mono fun z r=>(congrFun r.1 0).symm),
      pole_euler_congr (pole_euler_scale (t j) (w j)) (rows.mono fun z r=>(congrFun r.2.1 0).symm)⟩
  · exact ⟨pole_euler_congr (pole_euler_scale (-g) (w j)) (rows.mono fun z r=>(congrFun r.1 1).symm),
      pole_euler_congr (pole_euler_scale g (w i)) (rows.mono fun z r=>(congrFun r.2.1 1).symm)⟩

/-- All components of the lowered physical shape have degree minus one,
and those of the measured first variation of the pencil have degree zero. -/
theorem pole_tensor_weights {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) (k m : Fin 2) :
    poleEulerAt (poleShapeEntry L t n i j K k m) (-1) (K p) ∧
    poleEulerAt (poleVariationEntry L t i j K k m) 0 (K p) := by
  have pair:=pole_inverse_weights phys chart
  have term (s) (r : ℝ) (C : V → ℝ) (c : poleEulerAt C r (K p))
      (a : poleEulerAt (fun z=>poleInverseRow L K s z k) 0 (K p)) (b : poleEulerAt (fun z=>poleInverseRow L K s z m) 0 (K p)) :
      poleEulerAt (fun z=>(C z/t s)*poleInverseRow L K s z k*poleInverseRow L K s z m) r (K p) := by
    simpa only [add_zero,div_eq_inv_mul] using pole_euler_mul (pole_euler_mul (pole_euler_scale (t s)⁻¹ c) a) b
  have wt:=fun s=>(pole_principal_weights phys chart s).2
  constructor
  · exact pole_euler_congr (pole_euler_add (term i _ _ (wt i) (pair k).1 (pair m).1)
      (term j _ _ (wt j) (pair k).2 (pair m).2)) (Filter.Eventually.of_forall fun z=>(pole_shape_dyad _ _ _ _ _ _ _ _ _).symm)
  · exact pole_euler_add (term i _ _ (pole_euler_const (-(t i)⁻¹) _) (pair k).1 (pair m).1)
      (term j _ _ (pole_euler_const (-(t j)⁻¹) _) (pair k).2 (pair m).2)

end
end Ericksen.OneTwist
