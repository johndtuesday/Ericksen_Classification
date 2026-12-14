import Ericksen.SourceRigidChart
import Ericksen.CanonicalPlanePair

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt

/-- Planar unit translation and unit angular velocity are the two distinguished models. -/
def model (t ω : ℝ) (x : V) : V := ![-ω*x 1,t+ω*x 0,0]

def horizontalMatrix (a b : ℝ) : Mat := !![b,a,0;-a,b,0;0,0,1]

private def horizontalPose (o : V) (a b R : ℝ) (unit : a^2+b^2=1) : SourcePose where
  Q := horizontalMatrix a b
  unit := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [horizontalMatrix,mul_apply,Fin.sum_univ_three] <;> nlinarith only [unit]
  proper := by simp [horizontalMatrix,det_fin_three]; nlinarith only [unit]
  shift := o - (horizontalMatrix a b).mulVec (ray 0 R)

/-- An actual rigid coordinate change, speed normalization, and removal of
axial drift carrying the source field into its indicated model. -/
structure Fits (g : Generator 0) (o : V) (p : SourcePose) (s drift t ω R : ℝ) : Prop where
  mark : p.act (ray 0 R)=o
  axis : p.Q.mulVec (basisVector 2)=basisVector 2
  scale_ne : s≠0
  field : ∀ x,g.field (p.act x)=drift • basisVector 2 + s • p.Q.mulVec (model t ω x)

private theorem coordinates (g : Generator 0) (aligned : g.spin=g.spin 2 • basisVector 2) (x : V) :
    g.field x=![g.translation 0-g.spin 2*x 1,g.translation 1+g.spin 2*x 0,g.translation 2] := by
  simp only [Generator.field,zero_smul,zero_add,g.rotation_eq_cross]
  rw [show crossProduct g.spin x = crossProduct (g.spin 2 • basisVector 2) x from congrArg (fun a => crossProduct a x) aligned]
  funext i; fin_cases i <;> simp [crossProduct,basisVector] <;> ring

private theorem make_fit (g : Generator 0) (o : V) (a b s t ω R : ℝ) (unit : a^2+b^2=1)
    (nz : s≠0) (aligned : g.spin=g.spin 2 • basisVector 2) (speed : g.spin 2=s*ω)
    (vx : g.field o 0=s*(t+ω*R)*a) (vy : g.field o 1=s*(t+ω*R)*b) :
    Fits g o (horizontalPose o a b R unit) s (g.translation 2) t ω R := by
  refine ⟨?_,?_,nz,?_⟩
  · change (horizontalMatrix a b).mulVec (ray 0 R)+(o-(horizontalMatrix a b).mulVec (ray 0 R))=o; abel
  · funext i; fin_cases i <;> simp [horizontalPose,horizontalMatrix,basisVector,mulVec,dotProduct,Fin.sum_univ_three]
  · intro x; rw [coordinates g aligned] at vx vy ⊢
    funext i; fin_cases i <;>
      simp [SourcePose.act,horizontalPose,horizontalMatrix,model,ray,basisVector,mulVec,dotProduct,Fin.sum_univ_three,speed] at vx vy ⊢ <;>
      nlinarith only [vx,vy]

/-- Pointwise independence at the marked point gives a genuine source
normalization. The cylindrical mark has strictly positive radius. -/
theorem regular_orbit_normal_forms (g : Generator 0) (o : V)
    (aligned : g.spin=g.spin 2 • basisVector 2) (independent : ∀ t : ℝ,g.field o≠t • basisVector 2) :
    (∃ p s d,Fits g o p s d 1 0 0) ∨
    ∃ p s d R,0<R ∧ Fits g o p s d 0 1 R := by
  let x := g.field o 0; let y := g.field o 1; let n := Real.sqrt (x^2+y^2)
  have pos : 0<x^2+y^2 := by
    by_contra! h
    have xx : x=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
    have yy : y=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
    apply independent (g.field o 2)
    funext i; fin_cases i <;> simp [basisVector] <;> assumption
  have pn : 0<n := Real.sqrt_pos.2 pos
  have sq : n^2=x^2+y^2 := Real.sq_sqrt pos.le
  by_cases zero : g.spin 2=0
  · left
    have unit : (x/n)^2+(y/n)^2=1 := by field_simp [pn.ne']; nlinarith
    exact ⟨_,_,_,make_fit g o (x/n) (y/n) n 1 0 0 unit pn.ne' aligned (by simpa using zero)
      (by change x=_; field_simp [pn.ne']) (by change y=_; field_simp [pn.ne'])⟩
  · right
    let w := g.spin 2; let R := n / abs w
    have wp : 0 < abs w := abs_pos.mpr zero
    have rp : 0<R := div_pos pn wp
    have prod : w*R≠0 := mul_ne_zero zero rp.ne'
    have sr : (w*R)^2=n^2 := by dsimp [R]; rw [mul_pow,div_pow,sq_abs]; field_simp [zero]
    have unit : (x/(w*R))^2+(y/(w*R))^2=1 := by field_simp [prod]; nlinarith only [sr,sq]
    exact ⟨_,_,_,R,rp,make_fit g o (x/(w*R)) (y/(w*R)) w 0 1 R unit zero aligned (by simp [w])
      (by change x=_; simp only [one_mul,zero_add]; field_simp [zero,rp.ne'])
      (by change y=_; simp only [one_mul,zero_add]; field_simp [zero,rp.ne'])⟩

/-- The target generator after subtracting the axial drift and dividing by
the original second field's signed speed. -/
def adjusted (h : Generator 0) (v : V) (s d : ℝ) : Generator 0 where
  translation := s⁻¹ • (h.translation-d • v)
  rotation := s⁻¹ • h.rotation
  skew u w := by
    change dotProduct (s⁻¹ • h.rotation u) w+dotProduct u (s⁻¹ • h.rotation w)=0
    rw [smul_dotProduct,dotProduct_smul]; change s⁻¹*dot _ _ + s⁻¹*dot _ _ = 0
    rw [← mul_add,h.skew,mul_zero]

theorem adjusted_field (h : Generator 0) (v : V) (s d : ℝ) (y : V) :
    (adjusted h v s d).field y=s⁻¹ • (h.field y-d • v) := by
  simp [Generator.field,adjusted,smul_sub,smul_add]; abel

/-- Equivariance is transported through the measured source normalization,
including the actual target derivative and the original nonzero translation. -/
theorem Fits.transport {c : Chart} {g h : Generator 0} {v : V} {p : SourcePose} {s d t ω R : ℝ}
    (fit : Fits g c.base.coords p s d t ω R)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    let k := p.chart c (ray 0 R) fit.mark
    ∀ᶠ x in 𝓝 (ray 0 R),fderiv ℝ (placed k) x (basisVector 2)=v ∧
      fderiv ℝ (placed k) x (model t ω x)=(adjusted h v s d).field (placed k x) := by
  have tend : Tendsto p.act (𝓝 (ray 0 R)) (𝓝 c.base.coords) := by
    rw [← fit.mark]; exact ((SourcePose.linear p.Q).continuous.add continuous_const).continuousAt.tendsto
  filter_upwards [tend.eventually ax,tend.eventually pair,tend.eventually (c.openSource.mem_nhds c.hasBase)] with x a b hx
  rw [SourcePose.chart_derivative hx,SourcePose.chart_derivative hx,fit.axis]
  refine ⟨a,?_⟩
  rw [fit.field,map_add,map_smul,map_smul,a] at b
  rw [adjusted_field]
  change _=s⁻¹ • (h.field (placed c (p.act x))-d • v)
  rw [← b,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ fit.scale_ne,one_smul]

end
end Ericksen.OrbitPair
