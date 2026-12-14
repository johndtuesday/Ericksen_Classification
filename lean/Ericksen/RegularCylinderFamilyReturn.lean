import Ericksen.PhysicalOrbitModels
import Ericksen.PlaneExponential

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- At a positive cylindrical radius the posed source chart is smooth and
has Cartesian determinant equal to that radius for a proper pose. -/
theorem regular_cylindrical_source {g : Motion} (proper : g.Q.det=1) (v : V) :
    ContDiffAt ℝ 2 (g.act ∘ F3.source) v ∧ (jac (g.act ∘ F3.source) v).det=v 0 := by
  have sm:=cylinder_smooth v
  have sg : ContDiff ℝ ∞ g.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  refine ⟨(sg.of_le (by decide)).contDiffAt.comp v sm,?_⟩
  rw [jac_comp _ _ _ (g.act_deriv _).differentiableAt (sm.differentiableAt (by decide)),g.jac_act,F3.source_jac,det_mul,det_mul,proper,F3.rotation_det,one_mul,one_mul]
  simp [F3.scaleColumns,det_fin_three]

/-- Read a round orbit back in the ordinary cylindrical coordinates, including
the marked value and the sign of the square root. -/
theorem round_orbit_parameter_return {r k d a b : ℝ} (nz : k*b-d*a≠0) (g : Motion) :
    cylinderRateCoordinates r k d a b ![r,0,0]=0 ∧ ∀ v : V,0≤v 0 →
    roundOrbitMap g r k d a b (cylinderRateCoordinates r k d a b v)=g.act (F3.source v) := by
  constructor
  · ext i;fin_cases i <;> simp [cylinderRateCoordinates]
  · intro v pos
    obtain ⟨h₀,h₁,h₂⟩:=cylinder_rate_readback nz v
    dsimp only [roundOrbitMap]
    rw [h₀,h₁,h₂,Real.sqrt_sq pos];rfl

/-- For two circular cylindrical orbit developments one fixed parameter chart
gives precisely Family 3, with the signed radial ratio and the unit Jacobian
constraint. Either sign of either nonzero rate determinant is allowed. -/
theorem round_round_listed {c : Chart} {g h : Motion} {r k d a b t K D A B : ℝ}
    (proper : g.Q.det=1) (pr : 0<r) (pt : 0<t) (nz : k*b-d*a≠0) (nt : K*B-D*A≠0)
    (mark : roundOrbitMap g r k d a b 0=c.base.coords)
    (agree : ∀ᶠ q in 𝓝 (0:V),placed c (roundOrbitMap g r k d a b q)=roundOrbitMap h t K D A B q) :
    ∃ (s C k' d' a' b' : ℝ) (unit : s*(k'*b'-d'*a')=1),listedFamily c (.cylinderCylinder s C k' d' a' b' unit) := by
  let m:=k*b-d*a;let n:=K*B-D*A;let s:=m/n;let C:=t^2-s*r^2
  let k':=(K*b-D*a)/m;let d':=(D*k-K*d)/m;let a':=(A*b-B*a)/m;let b':=(B*k-A*d)/m
  have unit : s*(k'*b'-d'*a')=1:=by dsimp [s,k',d',a',b',m,n];field_simp [nz,nt];ring
  let f:=Family.cylinderCylinder s C k' d' a' b' unit
  let v₀:V:=![r,0,0];let L:=cylinderRateCoordinates r k d a b
  obtain ⟨zero,back⟩:=round_orbit_parameter_return nz g
  have base : g.act (f.source v₀)=c.base.coords:=by change g.act (F3.source v₀)=_;rw [←back v₀ pr.le,zero];exact mark
  have good : ∀ᶠ v in 𝓝 v₀,0<v 0:= (continuous_apply 0).continuousAt (lt_mem_nhds pr)
  have start : 0<s*(v₀ 0)^2+C:=by change 0<s*r^2+(t^2-s*r^2);nlinarith
  have pos : ∀ᶠ v in 𝓝 v₀,0<s*(v 0)^2+C:=(continuous_const.mul ((continuous_apply 0).pow 2) |>.add continuous_const).continuousAt (lt_mem_nhds start)
  have pull : Tendsto L (𝓝 v₀) (𝓝 0):=zero ▸ (cylinder_rate_coordinates_jet r k d a b).1.continuous.continuousAt.tendsto
  obtain ⟨sm,det⟩:=regular_cylindrical_source proper v₀
  refine ⟨s,C,k',d',a',b',unit,listed_of_parameter_germ c f g h v₀ base sm (det.trans_ne pr.ne') (good.and pos) ?_⟩
  filter_upwards [pull.eventually agree,good] with v eq p
  change placed c (g.act (F3.source v))=_
  rw [←back v p.le];refine eq.trans ?_
  apply congrArg h.act
  change cyl _ _ _ = cyl (Real.sqrt (s*(v 0)^2+C)) (k'*v 1+d'*v 2) (a'*v 1+b'*v 2)
  have rad : t^2+2*L v 0/(K*B-D*A)=s*(v 0)^2+C:=by dsimp [L,cylinderRateCoordinates,C,s,m,n];ring
  have ang : K*L v 1+D*L v 2=k'*v 1+d'*v 2:=by dsimp [L,cylinderRateCoordinates,k',d',m];ring
  have ax : A*L v 1+B*L v 2=a'*v 1+b'*v 2:=by dsimp [L,cylinderRateCoordinates,a',b',m];ring
  rw [rad,ang,ax]
end
end Ericksen.Variable
