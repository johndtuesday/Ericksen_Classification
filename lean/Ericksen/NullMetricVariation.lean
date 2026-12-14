import Ericksen.NullMaterialArea
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Spatial directional reading of a scalar in the original two leaf
labels, with the direction held fixed under material differentiation. -/
def nullLeafReading (q : V → ℝ) (v : V) (y : V) := v 0*pd 0 q y+v 2*pd 2 q y

/-- A fixed tangent to the middle leaf reads only the two spatial columns
of the ordinary derivative, even for an indefinite leaf metric. -/
theorem null_leaf_reading_apply (q : V → ℝ) (p v : V) (hv : v 1=0) :
    fderiv ℝ q p v=nullLeafReading q v p := by
  have e : v=v 0 • basisVector 0+v 2 • basisVector 2 := by funext i;fin_cases i <;> simp [basisVector,hv]
  conv_lhs => rw [e,map_add,map_smul,map_smul]
  rfl

/-- Transport a fixed material directional reading to the two derivatives
of its velocity in developed coordinates. -/
theorem null_material_direction {p : V} {l Z q : V → ℝ} {K : PartialHomeomorph V V}
    (placed : (K : V → V)=(fun y=>![y 1,l y,Z y])) (src : p∈K.source)
    (al : AnalyticAt ℝ l p) (az : AnalyticAt ℝ Z p) (aq : AnalyticAt ℝ q p)
    (back : AnalyticAt ℝ K.symm (K p)) (v : V) :
    AnalyticAt ℝ (nullLeafReading q v) p ∧
    pd 1 (nullLeafReading q v) p=pd 1 (nullMaterialVelocity K q) (K p)*nullLeafReading l v p+
      pd 2 (nullMaterialVelocity K q) (K p)*nullLeafReading Z v p := by
  have col (i : Fin 3) (hi : i≠1) := null_material_column placed src al az aq back hi
  have f (i : Fin 3) : AnalyticAt ℝ (fun y=>v i*pd i q y) p := analyticAt_const.mul (null_partial_analytic aq i)
  refine ⟨(f 0).add (f 2),?_⟩
  have d (i : Fin 3) : pd 1 (fun y=>v i*pd i q y) p=v i*pd 1 (pd i q) p := by
    rw [(null_partial_rules (f:=fun _=>v i) (differentiableAt_const _) (null_partial_analytic aq i).differentiableAt 1).2.2]
    simp [pd]
  unfold nullLeafReading
  rw [(null_partial_rules (f 0).differentiableAt (f 2).differentiableAt 1).1,d,d,col 0 (by decide),col 2 (by decide)]
  ring

/-- Material derivative of a diagonal metric coefficient in the pole
pencil, evaluated on a fixed spatial component of a tangent. -/
theorem null_principal_length_variation {L : Fin 3 → V → ℝ} {p : V} (i : Fin 3) (v t : ℝ)
    (reg : AnalyticAt ℝ (L i) p) :
    let h := fun y=>(netLapse L i y*v)^2/t
    AnalyticAt ℝ h p ∧ pd 1 h p=2*netLapse L 1 p*netShapeRate L 1 i p*h p := by
  let H := netLapse L i
  have a : AnalyticAt ℝ H p := reg.rexp'
  have da : pd 1 H p=H p*pd 1 (L i) p := by unfold pd H netLapse;rw [reg.differentiableAt.hasFDerivAt.exp.fderiv];rfl
  have av : DifferentiableAt ℝ (fun y=>H y*v) p := a.differentiableAt.mul_const v
  let D := fun y=>H y*v
  have sq : DifferentiableAt ℝ (fun y=>D y*D y) p := av.mul av
  have zero (z : ℝ) : pd 1 (fun _ : V=>z) p=0 := by simp [pd]
  refine ⟨?_,?_⟩
  · simp only [div_eq_mul_inv];exact ((a.mul analyticAt_const).pow 2).mul analyticAt_const
  have d : pd 1 D p=pd 1 H p*v := by
    rw [show pd 1 D p=_ from (null_partial_rules a.differentiableAt (g:=fun _=>v) (differentiableAt_const _) 1).2.2,zero];ring
  simp only [div_eq_mul_inv,pow_two]
  rw [(null_partial_rules sq (g:=fun _=>t⁻¹) (differentiableAt_const _) 1).2.2,zero,
    (null_partial_rules av av 1).2.2,d,da,net_pd_from_frame L 1 (L i)]
  dsimp only [D,H,netShapeRate];ring

/-- Differentiating the actual pullback metric at fixed principal labels
gives the velocity-strain quadratic form on every tangent. The right side
uses the physical principal shape rates. -/
theorem null_material_metric_variation {L : Fin 3 → V → ℝ} {p t : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (placed : (K : V → V)=(fun y=>![y 1,netLapse L 1 y,Z y]))
    (src : p∈K.source) (reg : ∀ i,AnalyticAt ℝ (L i) p) (az : AnalyticAt ℝ Z p)
    (back : AnalyticAt ℝ K.symm (K p))
    (metric : ∀ᶠ y in 𝓝 p,∀ v : V,v 1=0 →
      (netLapse L 0 y*v 0)^2/t 0+(netLapse L 2 y*v 2)^2/t 2=
      2*(fderiv ℝ (K : V → V) y v 1)*(fderiv ℝ (K : V → V) y v 2))
    (v : V) (hv : v 1=0) :
    let l := netLapse L 1
    let u := fderiv ℝ (K : V → V) p v
    let U := nullMaterialVelocity K l
    let Vz := nullMaterialVelocity K Z
    u 2*(pd 1 U (K p)*u 1+pd 2 U (K p)*u 2)+u 1*(pd 1 Vz (K p)*u 1+pd 2 Vz (K p)*u 2)=
    l p*(netShapeRate L 1 0 p*((netLapse L 0 p*v 0)^2/t 0)+netShapeRate L 1 2 p*((netLapse L 2 p*v 2)^2/t 2)) := by
  intro l u U Vz
  have al : AnalyticAt ℝ l p := (reg 1).rexp'
  have jets {y : V} (a : AnalyticAt ℝ l y) (b : AnalyticAt ℝ Z y) :
      fderiv ℝ (K : V → V) y v 1=nullLeafReading l v y ∧
      fderiv ℝ (K : V → V) y v 2=nullLeafReading Z v y := by
    rw [placed,(moving_null_chart_jacobian a b).2.2]
    exact ⟨null_leaf_reading_apply l y v hv,null_leaf_reading_apply Z y v hv⟩
  let H (i : Fin 3) := fun y=>(netLapse L i y*v i)^2/t i
  let X := nullLeafReading l v
  let Y := nullLeafReading Z v
  have h : (fun y=>H 0 y+H 2 y) =ᶠ[𝓝 p] (fun y=>2*(X y*Y y)) := by
    filter_upwards [metric,al.eventually_analyticAt,az.eventually_analyticAt] with y eq a b
    have j := jets a b
    rw [show H 0 y+H 2 y=_ from eq v hv,j.1,j.2];ring
  have h₁ (i) := null_principal_length_variation i (v i) (t i) (reg i)
  have x := null_material_direction placed src al az al back v
  have z := null_material_direction placed src al az az back v
  have xy : DifferentiableAt ℝ (fun y=>X y*Y y) p := x.1.differentiableAt.mul z.1.differentiableAt
  have e := pd_congr h 1
  rw [(null_partial_rules (h₁ 0).1.differentiableAt (h₁ 2).1.differentiableAt 1).1,
    (null_partial_rules (f:=fun _=>(2:ℝ)) (differentiableAt_const _) xy 1).2.2,
    (null_partial_rules x.1.differentiableAt z.1.differentiableAt 1).2.2,
    (h₁ 0).2,(h₁ 2).2,x.2,z.2] at e
  have zero : pd 1 (fun _ : V=>(2:ℝ)) p=0 := by simp [pd]
  rw [zero,zero_mul,zero_add] at e
  have v₁ : u 1=X p := (jets al az).1
  have v₂ : u 2=Y p := (jets al az).2
  rw [v₁,v₂];change _=l p*(netShapeRate L 1 0 p*H 0 p+netShapeRate L 1 2 p*H 2 p)
  dsimp only [U,Vz,l,X,Y,H] at *;linarith only [e]

end
end Ericksen.OneTwist
