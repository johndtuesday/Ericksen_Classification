import Ericksen.NullMetricVariation
import Ericksen.AnalyticNullTransport
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- A covariant component of the physical middle-pole shape in the
developed chart. Both tangent arguments come from differentiating the
actual inverse chart, and the eigenvalues are the principal shape rates. -/
def developedNullShape (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (i j : Fin 3) (y : V) :=
  let p := K.symm y
  let H := fderiv ℝ (K.symm : V → V) y
  let entry (k : Fin 3) := netShapeRate L 1 k p*(netLapse L k p)^2/t k*
    (H (basisVector i) k)*(H (basisVector j) k)
  entry 0+entry 2

/-- The three covariant shape entries in the developed chart are analytic
in time and space, from analytic principal log lengths and inverse chart. -/
theorem developed_null_shape_analytic {L : Fin 3 → V → ℝ} {t : V} {K : PartialHomeomorph V V} {y : V}
    (al : ∀ i,AnalyticAt ℝ (L i) (K.symm y)) (back : AnalyticAt ℝ K.symm y) (i j : Fin 3) :
    AnalyticAt ℝ (developedNullShape L t K i j) y := by
  have rate (k) : AnalyticAt ℝ (netShapeRate L 1 k) (K.symm y) := by
    unfold netShapeRate;rw [funext (netD_eq L 1 (L k))]
    exact (al 1).neg.rexp'.mul (null_partial_analytic (al k) 1)
  have col (m k : Fin 3) : AnalyticAt ℝ (fun z=>fderiv ℝ (K.symm : V → V) z (basisVector m) k) y :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ V (basisVector m : V)).analyticAt _).comp back.fderiv)
  unfold developedNullShape;simp only [div_eq_mul_inv]
  apply AnalyticAt.add <;> apply AnalyticAt.mul <;> first | exact col j _ | skip
  all_goals apply AnalyticAt.mul _ (col i _);apply AnalyticAt.mul _ analyticAt_const
  all_goals exact ((rate _).comp back).mul (((al _).rexp'.comp back).pow 2)

/-- Each developed shape entry yields the corresponding component of the
symmetric velocity differential. The mixed row follows by polarization
of the material first variation after applying the true inverse Jacobian. -/
theorem developed_null_strain {L : Fin 3 → V → ℝ} {p t : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (placed : (K : V → V)=(fun y=>![y 1,netLapse L 1 y,Z y])) (src : p∈K.source)
    (reg : ∀ i,AnalyticAt ℝ (L i) p) (az : AnalyticAt ℝ Z p) (back : AnalyticAt ℝ K.symm (K p))
    (metric : ∀ᶠ y in 𝓝 p,∀ v : V,v 1=0 →
      (netLapse L 0 y*v 0)^2/t 0+(netLapse L 2 y*v 2)^2/t 2=
      2*(fderiv ℝ (K : V → V) y v 1)*(fderiv ℝ (K : V → V) y v 2)) :
    let B := developedNullShape L t K
    let U := nullMaterialVelocity K (netLapse L 1)
    let Vz := nullMaterialVelocity K Z
    ∀ᶠ y in 𝓝 (K p),pd 1 Vz y=y 1*B 1 1 y ∧ pd 2 U y=y 1*B 2 2 y ∧
      pd 1 U y+pd 2 Vz y=2*y 1*B 1 2 y := by
  intro B U Vz
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  filter_upwards [lim.eventually (eventually_all.mpr fun i=>(reg i).eventually_analyticAt),
    lim.eventually az.eventually_analyticAt,lim.eventually (eventually_eventually_nhds.mpr metric),
    K.open_target.mem_nhds (K.map_source src),back.eventually_analyticAt] with y ar a met inside inv
  let o := K.symm y
  let l := netLapse L 1
  let H := fderiv ℝ (K.symm : V → V) y
  have hit : K o=y := K.right_inv inside
  have ai : AnalyticAt ℝ (K : V → V) o := placed ▸ (moving_null_chart_jacobian (ar 1).rexp' a).1
  have ir : AnalyticAt ℝ K.symm (K o) := by rw [hit];exact inv
  have same : ((K : V → V) ∘ (K.symm : V → V)) =ᶠ[𝓝 y] id := by
    filter_upwards [K.open_target.mem_nhds inside] with v hv;exact K.right_inv hv
  have deriv (v : V) : fderiv ℝ (K : V → V) o (H v)=v := by
    have e := DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) v
    rwa [fderiv_comp (f:=((K.symm : V → V))) (g:=(K : V → V)) y ai.differentiableAt inv.differentiableAt,fderiv_id,ContinuousLinearMap.comp_apply] at e
  let D (k : Fin 3) := netShapeRate L 1 k o*(netLapse L k o)^2/t k
  have x : y 1=l o := (congrArg (fun a : V=>a 1) hit.symm).trans (by rw [placed];rfl)
  have form (v : V) (zero : v 0=0) :
      v 2*(pd 1 U y*v 1+pd 2 U y*v 2)+v 1*(pd 1 Vz y*v 1+pd 2 Vz y*v 2)=
      y 1*(D 0*(H v 0)^2+D 2*(H v 2)^2) := by
    have e := congrArg (fun z : V=>z 0) (deriv v)
    have ao : AnalyticAt ℝ (netLapse L 1) o := (ar 1).rexp'
    rw [placed,(moving_null_chart_jacobian ao a).2.2] at e
    have hv : H v 1=0 := e.trans zero
    have u := null_material_metric_variation placed (K.symm.map_source inside) ar a ir met (H v) hv
    dsimp only at u; rw [deriv v,hit] at u
    calc _ = _ := u
         _ = _ := by rw [x];dsimp only [l,D];ring
  let e₁ : V := basisVector 1
  let e₂ : V := basisVector 2
  have one := form e₁ (by simp [e₁,e₂,basisVector])
  have two := form e₂ (by simp [e₁,e₂,basisVector])
  have both := form (e₁+e₂) (by simp [e₁,e₂,basisVector])
  rw [map_add] at both
  simp only [Pi.add_apply] at both
  change pd 1 Vz y=y 1*(D 0*(H e₁ 0)*(H e₁ 0)+D 2*(H e₁ 2)*(H e₁ 2)) ∧
    pd 2 U y=y 1*(D 0*(H e₂ 0)*(H e₂ 0)+D 2*(H e₂ 2)*(H e₂ 2)) ∧
    pd 1 U y+pd 2 Vz y=2*y 1*(D 0*(H e₁ 0)*(H e₂ 0)+D 2*(H e₁ 2)*(H e₂ 2))
  have entries : e₁ 1=1 ∧ e₁ 2=0 ∧ e₂ 1=0 ∧ e₂ 2=1 := by simp [e₁,e₂,basisVector]
  simp only [entries.1,entries.2.1,entries.2.2.1,entries.2.2.2,zero_add,add_zero,mul_zero,zero_mul,one_mul,mul_one] at one two both
  constructor
  · linarith only [one]
  constructor
  · linarith only [two]
  · linarith only [one,two,both]

end
end Ericksen.OneTwist
