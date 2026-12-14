import Ericksen.CylindricalForceRay

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian OrbitPair Matrix Tilt

/-- Euclidean generator with the indicated rotation multiple and an added
constant velocity. -/
def orbitCombination (t : Generator 0) (s : ℝ) (v : V) : Generator 0 :=
  KillingData.generator (s • t.spin,s • t.translation+v)

theorem orbitCombination_field (t : Generator 0) (s : ℝ) (v y : V) :
    (orbitCombination t s v).field y=s • t.field y+v := by
  rw [orbitCombination,KillingData.generator_field]
  simp [KillingData.field,Generator.field,t.rotation_eq_cross,smul_add,add_assoc]

/-- Raw angular, angular–axial and axial orbit readings on the ray.
Orthogonality of the target axis to the pure rotation keeps the same
constant velocity in the last two readings. -/
theorem pure_ray_gram (c : Chart) {R A B α : ℝ} (base : c.base.coords=ray 0 R)
    (h k : Generator 0) (v : V)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (angularGenerator.field x)=h.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x))
    (decomp : ∀ y,k.field y=α • h.field y+v)
    (orth : ∀ y,dotProduct (h.field y) v=0)
    (speed : ∀ᶠ r in 𝓝 R,speedSq h (placed c (ray 0 r))=A+B*r^2) :
    ∀ᶠ r in 𝓝 R,let H:=pullMetric (placed c) (ray 0 r)
      r^2*H 1 1=A+B*r^2 ∧ r*H 2 1=α*A+α*B*r^2 ∧
      H 2 2=(α^2*A+dotProduct v v)+(α^2*B)*r^2 := by
  have path : Tendsto (ray 0) (𝓝 R) (𝓝 c.base.coords) := base ▸ (ray_derivative 0 R).continuousAt.tendsto
  filter_upwards [path.eventually pair,path.eventually ax,speed,path.eventually (c.openSource.mem_nhds c.hasBase)] with r gp zp sp src
  let x:=ray 0 r
  let y:=placed c x
  have vel : angularGenerator.field x=r • basisVector 1 := by
    rw [angular_model]; ext i; fin_cases i <;> simp [model,x,ray,basisVector]
  have eq : r • fderiv ℝ (placed c) x (basisVector 1)=h.field y := by rw [←map_smul,←vel]; exact gp
  have dz : fderiv ℝ (placed c) x (basisVector 2)=α • h.field y+v := zp.trans (decomp y)
  have df : DifferentiableAt ℝ (placed c) (ray 0 r) := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).differentiableAt (by simp)
  dsimp only
  simp only [entry_reading (placed c) df,derivativeMetric]
  change dotProduct (h.field y) (h.field y)=A+B*r^2 at sp
  have ov := orth y
  have vo : dotProduct v (h.field y)=0 := (dotProduct_comm _ _).trans ov
  change r^2*dotProduct _ _=_ ∧ r*dotProduct _ _=_ ∧ dotProduct _ _=_
  constructor
  · rw [←sp,←eq,smul_dotProduct,dotProduct_smul]; change _=r*(r*_); ring
  constructor
  · change r*dotProduct (fderiv ℝ (placed c) x (basisVector 2)) (fderiv ℝ (placed c) x (basisVector 1))=_
    rw [←show dotProduct (fderiv ℝ (placed c) x (basisVector 2)) (r • fderiv ℝ (placed c) x (basisVector 1)) =
      r*dotProduct _ _ from dotProduct_smul _ _ _,eq,dz,add_dotProduct,smul_dotProduct,vo,sp]; simp only [smul_eq_mul]; ring
  · change dotProduct (fderiv ℝ (placed c) x (basisVector 2)) (fderiv ℝ (placed c) x (basisVector 2))=_
    rw [dz]; simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,ov,vo,sp,smul_eq_mul]; ring

/-- The axial and speed identities in physical coordinates supply both
Killing columns and all six coefficients of the orbit block in a proper
material rotation chart. -/
theorem normalized_axial_orbits (c : Chart) (s t : Generator 0) (n R a b C : ℝ)
    (p : SourcePose) (pn : 0<n) (nb : b≠0) (mark : p.act (ray 0 R)=c.base.coords)
    (axis : s.spin=n • p.Q.mulVec (basisVector 2))
    (angle : ∀ x,s.field (p.act x)=n • p.Q.mulVec (angularGenerator.field x))
    (pure : dot t.spin t.translation=0)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x s.spin=a • t.field (placed c x)+b • t.spin)
    (speed : ∀ᶠ x in 𝓝 c.base.coords,speedSq s x-b*speedSq t (placed c x)=C) :
    let c' := p.chart c (ray 0 R) mark
    ∃ h k : Generator 0, ∃ v : V,
      (∀ᶠ x in 𝓝 c'.base.coords,fderiv ℝ (placed c') x (angularGenerator.field x)=h.field (placed c' x)) ∧
      (∀ᶠ x in 𝓝 c'.base.coords,fderiv ℝ (placed c') x (basisVector 2)=k.field (placed c' x)) ∧
      (∀ y,k.field y=a • h.field y+v) ∧ (∀ y,dotProduct (h.field y) v=0) ∧
      (∀ᶠ r in 𝓝 R,speedSq h (placed c' (ray 0 r))=(-C/(b*n^2))+b⁻¹*r^2) := by
  let c':=p.chart c (ray 0 R) mark
  let v:=(n⁻¹*b) • t.spin
  let h:=orbitCombination t n⁻¹ 0
  let k:=orbitCombination t (a*n⁻¹) v
  have hv (y : V) : h.field y=n⁻¹ • t.field y := by simp [h,orbitCombination_field]
  have kv (y : V) : k.field y=a • h.field y+v := by rw [hv,smul_smul]; exact orbitCombination_field .. 
  have ortho (y : V) : dotProduct (h.field y) v=0 := by
    rw [hv,smul_dotProduct,dotProduct_smul,dotProduct_comm (t.field y)]
    simp [Generator.field,t.rotation_eq_cross,dotProduct_add,dot_self_cross,show dotProduct t.spin t.translation=0 from pure]
  have src : Tendsto p.act (𝓝 (ray 0 R)) (𝓝 c.base.coords) := by
    rw [←mark]; exact ((SourcePose.linear p.Q).continuous.add continuous_const).continuousAt.tendsto
  have push : ∀ᶠ x in 𝓝 (ray 0 R),fderiv ℝ (placed c') x (angularGenerator.field x)=h.field (placed c' x) ∧
      fderiv ℝ (placed c') x (basisVector 2)=k.field (placed c' x) := by
    filter_upwards [src.eventually (c.openSource.mem_nhds c.hasBase),src.eventually pair,src.eventually ax] with x hx gp zp
    rw [SourcePose.chart_derivative hx,SourcePose.chart_derivative hx,hv,kv,hv]
    rw [angle,map_smul] at gp; rw [axis,map_smul] at zp
    constructor
    · change _=n⁻¹ • t.field (placed c (p.act x)); rw [←gp,smul_smul,inv_mul_cancel₀ pn.ne',one_smul]
    · have eq:=congrArg (fun w : V=> n⁻¹ • w) zp
      simpa [smul_add,smul_smul,pn.ne',mul_comm n⁻¹ a,v] using eq
  refine ⟨h,k,v,push.mono (fun _ e=>e.1),push.mono (fun _ e=>e.2),kv,ortho,?_⟩
  have path: Tendsto (ray 0) (𝓝 R) (𝓝 (ray 0 R)) := (ray_derivative 0 R).continuousAt.tendsto
  filter_upwards [path.eventually (src.eventually speed)] with r e
  have angular : angularGenerator.field (ray 0 r)=r • basisVector 1 := by
    rw [angular_model]; ext i; fin_cases i <;> simp [model,ray,basisVector]
  have length : dotProduct (p.Q.mulVec (basisVector 1)) (p.Q.mulVec (basisVector 1))=1 := by
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]; norm_num [basisVector,dotProduct,Fin.sum_univ_three]
  change speedSq s (p.act (ray 0 r))-b*speedSq t (placed c' (ray 0 r))=C at e
  let Vt:=dotProduct (t.field (placed c' (ray 0 r))) (t.field (placed c' (ray 0 r)))
  change dotProduct (s.field (p.act (ray 0 r))) (s.field (p.act (ray 0 r)))-b*Vt=C at e
  simp only [angle,angular,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,length] at e
  have value : Vt=((n*r)^2-C)/b := (eq_div_iff nb).2 (by linarith only [e,show n*(r*(n*(r*1)))=(n*r)^2 by ring])
  change dotProduct (h.field (placed c' (ray 0 r))) (h.field (placed c' (ray 0 r)))=_
  rw [hv,smul_dotProduct,dotProduct_smul]
  change n⁻¹*(n⁻¹*Vt)=_
  rw [value]; field_simp [pn.ne',nb]; ring

end
end Ericksen.Plane
