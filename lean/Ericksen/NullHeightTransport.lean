import Ericksen.NullMaterialPullback
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The actual Hessian and two material velocity readings on the physical image germ. -/
def nullHeightReadings (L : Fin 3 → V → ℝ) (t : V) (Z : V → ℝ) (K : PartialHomeomorph V V)
    (w : V → ℝ) (k : ℝ → ℝ) (q : V) : Prop :=
  let B:=developedNullShape L t K
  ∀ᶠ y in 𝓝 q,pd 1 (pd 1 w) y=B 1 1 y ∧ pd 2 (pd 1 w) y=B 1 2 y ∧ pd 2 (pd 2 w) y=B 2 2 y ∧
    nullMaterialVelocity K (netLapse L 1) y=nullVelocityX w y+k (y 0) ∧ nullMaterialVelocity K Z y=nullVelocityZ w y

/-- The height derivative pulled back to the material chart differentiates
along each principal label as the corresponding shape rate times the lapse
differential. This applies to the specified potential and its affine gauge. -/
theorem physical_null_height_gradient {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {t : V} {Z w : V → ℝ} {k : ℝ → ℝ} {K : PartialHomeomorph V V} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (reg : ∀ i,AnalyticAt ℝ (L i) F.base.coords)
    (ch : isMovingMiddlePoleChart L t F.base.coords Z K) (aw : AnalyticAt ℝ w (K F.base.coords))
    (meas : nullHeightReadings L t Z K w k (K F.base.coords)) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i : Fin 3,i≠1 →
      pd i ((pd 2 w) ∘ K) y=netShapeRate L 1 i y*pd i (netLapse L 1) y := by
  obtain ⟨P,ap,a,b⟩:=physical_null_shape_primitive pos inj net reg ch (q:=netLapse L 1) (by simp)
  obtain ⟨aq,row⟩:=developed_null_shape_row ch ap (j:=2) (Or.inr ⟨rfl,rfl⟩) a b
  have eq : ((P ∘ K.symm) ∘ K) =ᶠ[𝓝 F.base.coords] P := by
    filter_upwards [K.open_source.mem_nhds ch.2.1] with y hy;exact congrArg P (K.left_inv hy)
  have lim:=ch.2.2.1.continuousAt.tendsto
  filter_upwards [null_forward_partial ch (null_partial_analytic aw 2),null_forward_partial ch aq,
    lim.eventually (row.and (aw.eventually_analyticAt.and meas)),eventually_eventually_nhds.mpr eq,a,b] with y u v h same h₀ h₂
  intro i hi
  have e:=v i
  rw [pd_congr same i] at e
  have zero : basisVector i 1=0 := by simp [basisVector,hi,Ne.symm hi]
  rw [u i,zero,zero_mul,zero_add,pd_commute h.2.1.contDiffAt 1 2,h.2.2.2.1,h.2.2.2.2.1]
  rw [zero,zero_mul,zero_add,h.1 1 (by decide),h.1 2 (by decide)] at e
  rw [←e];fin_cases i
  · exact h₀
  · exact (hi rfl).elim
  · exact h₂

/-- The normalized horizontal velocity gives the principal-time derivative
of the actual lapse on the source, including the time-only translation. -/
theorem null_material_lapse_transport {L : Fin 3 → V → ℝ} {t p : V} {Z w : V → ℝ}
    {k : ℝ → ℝ} {K : PartialHomeomorph V V} (ch : isMovingMiddlePoleChart L t p Z K)
    (meas : nullHeightReadings L t Z K w k (K p)) :
    pd 1 (netLapse L 1) =ᶠ[𝓝 p] fun y=>netLapse L 1 y*((pd 2 w) ∘ K) y+k (y 1) := by
  filter_upwards [ch.2.2.1.continuousAt.tendsto.eventually meas,K.open_source.mem_nhds ch.2.1] with y h inside
  have v:=h.2.2.2.1
  simp only [nullMaterialVelocity,K.left_inv inside,nullVelocityX] at v
  simpa only [ch.1,Function.comp_apply] using v

/-- Material differentiation of the height reading gives the Riccati
combination, directly from its two spatial derivatives and lapse transport. -/
theorem null_material_height_evolution {l h : V → ℝ} {S : Fin 3 → V → ℝ} {k : ℝ → ℝ} {p : V}
    (al : AnalyticAt ℝ l p) (ah : AnalyticAt ℝ h p) (ak : AnalyticAt ℝ k (p 1))
    (ar : ∀ i,AnalyticAt ℝ (S i) p)
    (height : ∀ᶠ y in 𝓝 p,∀ i : Fin 3,i≠1 → pd i h y=S i y*pd i l y)
    (vel : pd 1 l =ᶠ[𝓝 p] fun y=>l y*h y+k (y 1)) :
    ∀ᶠ y in 𝓝 p,∀ i : Fin 3,i≠1 →
      pd i (pd 1 h) y-h y*pd i h y=(pd 1 (S i) y+l y*(S i y)^2)*pd i l y := by
  filter_upwards [eventually_eventually_nhds.mpr height,eventually_eventually_nhds.mpr vel,al.eventually_analyticAt,
    ah.eventually_analyticAt,(continuousAt_apply 1 p).tendsto.eventually ak.eventually_analyticAt,
    eventually_all.mpr fun i=>(ar i).eventually_analyticAt] with y rows v a b c s
  intro i hi
  have eq:=pd_congr (rows.mono fun _ z=>z i hi) 1
  have e:=pd_congr v i
  have ct : AnalyticAt ℝ (fun z : V=>k (z 1)) y := c.comp (f:=fun z : V=>z 1) ((ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).analyticAt y)
  rw [(null_partial_rules (f:=fun z=>l z*h z) (a.mul b).differentiableAt ct.differentiableAt i).1,
    (null_partial_rules a.differentiableAt b.differentiableAt i).2.2,null_principal_time_partial c hi,add_zero] at e
  rw [(null_partial_rules (s i).differentiableAt (null_partial_analytic a i).differentiableAt 1).2.2,
    pd_commute a.contDiffAt 1 i,e] at eq
  rw [pd_commute b.contDiffAt i 1,eq,rows.self_of_nhds i hi];ring

end
end Ericksen.OneTwist
