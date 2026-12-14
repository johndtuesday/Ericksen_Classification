import Ericksen.PhysicalMovingNullPole
import Ericksen.NullVelocityGauge
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The material time derivative of a developing coordinate, expressed
on the target of its specified local inverse. -/
def nullMaterialVelocity (K : PartialHomeomorph V V) (q : V → ℝ) (y : V) := pd 1 q (K.symm y)

/-- At fixed middle time, spatial derivatives of a material coordinate
rate are the two developed velocity derivatives applied to the material
Jacobian column. The mixed derivatives commute by joint analyticity. -/
theorem null_material_column {l Z q : V → ℝ} {K : PartialHomeomorph V V} {p : V}
    (placed : (K : V → V)=(fun y=>![y 1,l y,Z y])) (src : p∈K.source)
    (al : AnalyticAt ℝ l p) (az : AnalyticAt ℝ Z p) (aq : AnalyticAt ℝ q p)
    (back : AnalyticAt ℝ K.symm (K p)) {i : Fin 3} (hi : i≠1) :
    pd 1 (pd i q) p=pd 1 (nullMaterialVelocity K q) (K p)*pd i l p+
      pd 2 (nullMaterialVelocity K q) (K p)*pd i Z p := by
  let U := nullMaterialVelocity K q
  have rate := null_partial_analytic aq 1
  have Ureg : AnalyticAt ℝ U (K p) := (show AnalyticAt ℝ (pd 1 q) (K.symm (K p)) by
    rw [K.left_inv src];exact rate).comp back
  have same : pd 1 q =ᶠ[𝓝 p] U ∘ K := by
    filter_upwards [K.open_source.mem_nhds src] with y hy
    simp [U,nullMaterialVelocity,K.left_inv hy]
  have fwd : AnalyticAt ℝ (K : V → V) p := placed ▸ (moving_null_chart_jacobian al az).1
  rw [pd_commute aq.contDiffAt 1 i,pd_congr same i]
  change fderiv ℝ (U ∘ K) p (basisVector i)=_
  rw [fderiv_comp p Ureg.differentiableAt fwd.differentiableAt,ContinuousLinearMap.comp_apply]
  have col : fderiv ℝ (K : V → V) p (basisVector i)=
      pd i l p • basisVector 1+pd i Z p • basisVector 2 := by
    rw [placed,(moving_null_chart_jacobian al az).2.2]
    funext j;fin_cases j <;> simp [pd,basisVector,hi,Ne.symm hi]
  rw [col,map_add,map_smul,map_smul]
  change pd i l p*pd 1 U (K p)+pd i Z p*pd 2 U (K p)=_
  ring

/-- The derivative at fixed material labels of the oriented area
Jacobian equals that Jacobian times the divergence of the actual
coordinate velocity. This identity uses no assumed evolution law. -/
theorem null_material_jacobian_derivative {l Z : V → ℝ} {K : PartialHomeomorph V V} {p : V}
    (placed : (K : V → V)=(fun y=>![y 1,l y,Z y])) (src : p∈K.source)
    (al : AnalyticAt ℝ l p) (az : AnalyticAt ℝ Z p) (back : AnalyticAt ℝ K.symm (K p)) :
    pd 1 (nullSpatialJac l Z) p=nullSpatialJac l Z p*
      (pd 1 (nullMaterialVelocity K l) (K p)+pd 2 (nullMaterialVelocity K Z) (K p)) := by
  have row₀ {q : V → ℝ} (aq : AnalyticAt ℝ q p) := null_material_column (i:=0) placed src al az aq back (by decide)
  have row₂ {q : V → ℝ} (aq : AnalyticAt ℝ q p) := null_material_column (i:=2) placed src al az aq back (by decide)
  have a (i) := (null_partial_analytic al i).differentiableAt
  have b (i) := (null_partial_analytic az i).differentiableAt
  have x : DifferentiableAt ℝ (fun y=>pd 0 l y*pd 2 Z y) p := (a 0).mul (b 2)
  have z : DifferentiableAt ℝ (fun y=>pd 2 l y*pd 0 Z y) p := (a 2).mul (b 0)
  unfold nullSpatialJac
  rw [(null_partial_rules x z 1).2.1,(null_partial_rules (a 0) (b 2) 1).2.2,
    (null_partial_rules (a 2) (b 0) 1).2.2,row₀ al,row₂ al,row₀ az,row₂ az];ring

/-- A normalized developing chart of a physical net has analytic
material velocities and satisfies the area law throughout its image germ.
The product of the lapse and the signed spatial Jacobian is constant. -/
theorem physical_null_area_transport {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {K : PartialHomeomorph V V} {Z : V → ℝ} {c : ℝ} (net : physicalPrincipalNet f F J L)
    (hc : c≠0) (placed : (K : V → V)=(fun y=>![y 1,netLapse L 1 y,Z y]))
    (src : F.base.coords∈K.source) (forward : AnalyticAt ℝ (K : V → V) F.base.coords)
    (back : AnalyticAt ℝ K.symm (K F.base.coords))
    (density : ∀ᶠ y in 𝓝 F.base.coords,c*nullSpatialJac (netLapse L 1) Z y=netLapse L 0 y*netLapse L 2 y) :
    let p := F.base.coords
    let l := netLapse L 1
    let U := nullMaterialVelocity K l
    let Vz := nullMaterialVelocity K Z
    (∀ᶠ y in 𝓝 p,l y*nullSpatialJac l Z y=c⁻¹) ∧
    AnalyticAt ℝ U (K p) ∧ AnalyticAt ℝ Vz (K p) ∧
    ∀ᶠ y in 𝓝 (K p),y 1*(pd 1 U y+pd 2 Vz y)+U y=0 := by
  intro p l U Vz
  have fwd (i : Fin 3) : AnalyticAt ℝ (fun y=>K y i) p :=
    ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp forward
  have al : AnalyticAt ℝ l p := by simpa only [placed] using fwd 1
  have az : AnalyticAt ℝ Z p := by simpa only [placed] using fwd 2
  have const : ∀ᶠ y in 𝓝 p,l y*nullSpatialJac l Z y=c⁻¹ := by
    filter_upwards [net.2.2.2,density] with y h e
    have vol := h.2.1;rw [Fin.sum_univ_three] at vol
    have norm : netLapse L 1 y*(netLapse L 0 y*netLapse L 2 y)=1 := by
      unfold netLapse;rw [←Real.exp_add,←Real.exp_add,show L 1 y+(L 0 y+L 2 y)=0 by linarith,Real.exp_zero]
    apply (mul_right_cancel₀ hc)
    calc
      _ = l y*(c*nullSpatialJac l Z y) := by ring
      _ = 1 := e ▸ norm
      _ = _ := (inv_mul_cancel₀ hc).symm
  have coord {q : V → ℝ} (a : AnalyticAt ℝ q p) : AnalyticAt ℝ (nullMaterialVelocity K q) (K p) :=
    (show AnalyticAt ℝ (pd 1 q) (K.symm (K p)) by rw [K.left_inv src];exact null_partial_analytic a 1).comp back
  refine ⟨const,coord al,coord az,?_⟩
  have visit : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by
    simpa only [K.left_inv src] using back.continuousAt.tendsto
  filter_upwards [visit.eventually (eventually_eventually_nhds.mpr const),visit.eventually al.eventually_analyticAt,
    visit.eventually az.eventually_analyticAt,K.open_target.mem_nhds (K.map_source src),
    back.eventually_analyticAt] with v eq a b inside ib
  let y := K.symm v
  have fy : K y=v := K.right_inv inside
  have k := null_material_jacobian_derivative placed (K.symm.map_source inside) a b (by change AnalyticAt ℝ K.symm (K y); rw [fy];exact ib)
  have detReg : AnalyticAt ℝ (nullSpatialJac l Z) y := ((null_partial_analytic a 0).mul
    (null_partial_analytic b 2)).sub ((null_partial_analytic a 2).mul (null_partial_analytic b 0))
  have zero := pd_congr (f:=fun z=>l z*nullSpatialJac l Z z) (g:=fun _=>c⁻¹) eq 1
  rw [(null_partial_rules a.differentiableAt detReg.differentiableAt 1).2.2,k,fy] at zero
  have nz : nullSpatialJac l Z y≠0 := by
    intro e;have h := eq.self_of_nhds
    change l y*nullSpatialJac l Z y=c⁻¹ at h;rw [e,mul_zero] at h;exact (inv_ne_zero hc) h.symm
  have val : v 1=l y := by
    calc v 1=K y 1 := congrArg (fun z : V=>z 1) fy.symm
         _ = _ := by rw [placed];rfl
  change pd 1 l y*nullSpatialJac l Z y+l y*(nullSpatialJac l Z y*(pd 1 U v+pd 2 Vz v))=
    pd 1 (fun _=>c⁻¹) y at zero
  have constant : pd 1 (fun _ : V=>c⁻¹) y=0 := by simp [pd]
  rw [constant] at zero
  rw [val];apply (mul_right_cancel₀ nz : ∀ {a b : ℝ},a*nullSpatialJac l Z y=b*nullSpatialJac l Z y → a=b)
  change (l y*(pd 1 U v+pd 2 Vz v)+pd 1 l y)*_=0*_
  linarith only [zero]

end
end Ericksen.OneTwist
