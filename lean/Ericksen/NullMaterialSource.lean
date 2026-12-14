import Ericksen.NullHeightTransport
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The scalar chi of (N4), using the time derivative at fixed developed
coordinates and the measured gauge translation. -/
def nullDevelopedSource (w : V → ℝ) (k : ℝ → ℝ) (y : V) :=
  pd 0 w y+y 1*pd 1 w y*pd 2 w y-w y*pd 2 w y+k (y 0)*pd 1 w y

/-- The vertical derivative of chi is advection of the height reading
minus its square, with the two normalized material velocity components. -/
theorem null_developed_source_jet {w : V → ℝ} {k : ℝ → ℝ} {y : V}
    (aw : AnalyticAt ℝ w y) (ak : AnalyticAt ℝ k (y 0)) :
    AnalyticAt ℝ (nullDevelopedSource w k) y ∧
    pd 2 (nullDevelopedSource w k) y=pd 0 (pd 2 w) y+
      (nullVelocityX w y+k (y 0))*pd 1 (pd 2 w) y+nullVelocityZ w y*pd 2 (pd 2 w) y-(pd 2 w y)^2 := by
  let v:=pd 2 w;let u:=pd 1 w;let t:=fun z : V=>k (z 0)
  have a:=null_partial_analytic aw 0;have b:=null_partial_analytic aw 1;have c:=null_partial_analytic aw 2
  have e : AnalyticAt ℝ t y := ak.comp (f:=fun z : V=>z 0) ((ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).analyticAt y)
  have vz := (null_velocity_jets aw).2.1
  have split : nullDevelopedSource w k=fun z=>pd 0 w z+nullVelocityZ w z*v z+t z*u z := by
    funext z;dsimp [nullDevelopedSource,nullVelocityZ,t,u,v];ring
  rw [split];refine ⟨(a.add (vz.mul c)).add (e.mul b),?_⟩
  rw [(null_partial_rules (f:=fun z=>pd 0 w z+nullVelocityZ w z*v z) (g:=fun z=>t z*u z) (a.add (vz.mul c)).differentiableAt (e.mul b).differentiableAt 2).1,
    (null_partial_rules (g:=fun z=>nullVelocityZ w z*v z) a.differentiableAt (vz.mul c).differentiableAt 2).1,
    (null_partial_rules (g:=v) vz.differentiableAt c.differentiableAt 2).2.2,
    (null_partial_rules (g:=u) e.differentiableAt b.differentiableAt 2).2.2,
    ((null_velocity_jets aw).2.2 2).2]
  dsimp only [u,v,t]
  rw [null_time_horizontal ak (by decide),pd_commute aw.contDiffAt 2 0,pd_commute aw.contDiffAt 2 1]
  simp [nullVelocityX,basisVector];ring

/-- At fixed principal labels the height derivative of chi equals the
ordinary principal-time derivative of the pulled height reading minus
its square, on the whole material germ. -/
theorem null_source_material_identity {L : Fin 3 → V → ℝ} {t p : V} {Z w : V → ℝ}
    {k : ℝ → ℝ} {K : PartialHomeomorph V V} (ch : isMovingMiddlePoleChart L t p Z K)
    (aw : AnalyticAt ℝ w (K p)) (ak : AnalyticAt ℝ k (K p 0))
    (meas : nullHeightReadings L t Z K w k (K p)) :
    let h:=(pd 2 w) ∘ K
    (pd 2 (nullDevelopedSource w k)) ∘ K =ᶠ[𝓝 p] fun y=>pd 1 h y-(h y)^2 := by
  intro h
  have lim:=ch.2.2.1.continuousAt.tendsto
  filter_upwards [null_forward_partial ch (null_partial_analytic aw 2),lim.eventually meas,
    lim.eventually aw.eventually_analyticAt,lim.eventually ((continuousAt_apply 0 (K p)).tendsto.eventually ak.eventually_analyticAt),
    K.open_source.mem_nhds ch.2.1] with y row r a b inside
  have x:=r.2.2.2.1;have z:=r.2.2.2.2
  simp only [nullMaterialVelocity,K.left_inv inside] at x z
  change pd 2 (nullDevelopedSource w k) (K y)=pd 1 ((pd 2 w) ∘ K) y-_
  rw [(null_developed_source_jet a b).2,row 1,x,z]
  simp [basisVector,h]

/-- The variation U is jointly analytic on the developed germ, as a
linear combination of the two measured metric numerators. -/
theorem null_vertical_variation_analytic {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (ch : isMovingMiddlePoleChart L t p Z K) (reg : ∀ i,AnalyticAt ℝ (L i) p) :
    AnalyticAt ℝ (nullPencilVariation L t K 2 2) (K p) := by
  have a (i : Fin 3) : AnalyticAt ℝ (L i) (K.symm (K p)) := by rw [K.left_inv ch.2.1];exact reg i
  have term (i : Fin 3) := null_metric_numerator_analytic i 2 2 (a i) ch.2.2.2.1
  rw [(null_pencil_resolvents L t K 2 2 0).2]
  exact ((term 0).mul analyticAt_const).add ((term 2).mul analyticAt_const)

end
end Ericksen.OneTwist
