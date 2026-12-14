import Ericksen.SphericalCartesianSeed

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The norm-square polynomial and the infinitesimal radial-line test
extend across a hypothetical spherical center. Their Cartesian entries
are analytic for every analytic vector field. -/
theorem spherical_cartesian_polynomials {F G:V→V} {x:V}
    (f:AnalyticAt ℝ F x) (g:AnalyticAt ℝ G x) :
    AnalyticAt ℝ (fun y=>dot (F y) (G y)) x ∧ AnalyticAt ℝ (fun y=>crossProduct (F y) (G y)) x := by
  have fc (i:Fin 3):=((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp f
  have gc (i:Fin 3):=((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp g
  constructor
  · exact Finset.univ.analyticAt_sum fun i _=>(fc i).mul (gc i)
  · apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact ((fc 1).mul (gc 2)).sub ((fc 2).mul (gc 1))
    · exact ((fc 2).mul (gc 0)).sub ((fc 0).mul (gc 2))
    · exact ((fc 0).mul (gc 1)).sub ((fc 1).mul (gc 0))

/-- If the aligned map preserves radial lines, zero material and spatial
radii occur together. The proof evaluates the actual derivative of the
cross product at a putative center in three independent directions. -/
theorem radial_center_equivalence {F:V→V} {x:V} (df:DifferentiableAt ℝ F x)
    (onto:Function.Surjective (fderiv ℝ F x))
    (line:∀ᶠ y in 𝓝 x,crossProduct y (F y)=0) : x=0 ↔ F x=0 := by
  have der:=(show (fun y=>crossProduct y (F y)) =ᶠ[𝓝 x] (fun _=>(0:V)) from line).fderiv_eq (𝕜:=ℝ)
  have col (v:V):crossProduct v (F x)+crossProduct x (fderiv ℝ F x v)=0:=by
    have e:=cross_reading_derivative (g:=id) (m:=F) differentiableAt_id df v
    change fderiv ℝ (fun y=>crossProduct y (F y)) x v=_ at e
    rw [der,fderiv_const,fderiv_id] at e;exact e.symm
  constructor
  · intro h;apply zero_basis_rotations;intro i
    have e:=col (basisVector i);rw [h,LinearMap.map_zero₂,add_zero] at e;simpa only [h] using e
  · intro h;apply zero_basis_rotations;intro i
    obtain ⟨v,hv⟩:=onto (basisVector i)
    have e:=col v;rw [h,map_zero,zero_add,hv] at e
    rw [←cross_anticomm x (basisVector i),e,neg_zero]

/-- For nonzero cubic offset the connected analytic region contains neither
center. The polynomial obtained by squaring the signed cube identity can be
evaluated at a center even though the ordinary radius is not analytic there. -/
theorem exclude_spherical_centers {F:V→V} {U:Set V} (op:IsOpen U) (conn:IsPreconnected U)
    (af:AnalyticOnNhd ℝ F U) (onto:∀ x∈U,Function.Surjective (fderiv ℝ F x))
    {p:V} (hp:p∈U) {e C:ℝ} (offset:C≠0)
    (seed:∀ᶠ x in 𝓝 p,let R:=normRadius x;let r:=normRadius (F x)
      0<R ∧ 0<r ∧ F x=(r/R) • x ∧ r^3=e*R^3+C) :
    ∀ x∈U,x≠0 ∧ F x≠0 := by
  let u (x:V):=dot x x
  let v (x:V):=dot (F x) (F x)
  let P (x:V):=(v x^3-e^2*u x^3-C^2)^2
  let H (x:V):=4*e^2*C^2*u x^3
  have au (x:V) : AnalyticAt ℝ u x:=(spherical_cartesian_polynomials analyticAt_id analyticAt_id).1
  have av (x:V) (h:x∈U) : AnalyticAt ℝ v x:=(spherical_cartesian_polynomials (af x h) (af x h)).1
  have ap : AnalyticOnNhd ℝ P U:=fun x h=>((((av x h).pow 3).sub (analyticAt_const.mul ((au x).pow 3))).sub analyticAt_const).pow 2
  have ah : AnalyticOnNhd ℝ H U:=fun x _=>analyticAt_const.mul ((au x).pow 3)
  have poly : P =ᶠ[𝓝 p] H:=by
    filter_upwards [seed] with x hx
    let R:=normRadius x;let r:=normRadius (F x)
    have rvol:r^3=e*R^3+C:=hx.2.2.2
    have xx:u x^3=(R^3)^2:=by rw [show u x=R^2 from (radial_length_square x).2.1.symm];ring
    have yy:v x^3=(r^3)^2:=by rw [show v x=r^2 from (radial_length_square _).2.1.symm];ring
    dsimp only [P,H];rw [xx,yy,rvol];ring
  have all:=ap.eqOn_of_preconnected_of_eventuallyEq ah conn hp poly
  have crossA : AnalyticOnNhd ℝ (fun x=>crossProduct x (F x)) U:=fun x hx=>(spherical_cartesian_polynomials analyticAt_id (af x hx)).2
  have cross0 : (fun x=>crossProduct x (F x)) =ᶠ[𝓝 p] (fun _=>0):=by
    filter_upwards [seed] with x h;rw [h.2.2.1,map_smul,cross_self,smul_zero]
  have crossU:=crossA.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) conn hp cross0
  intro x hx
  have centers:=radial_center_equivalence (af x hx).differentiableAt (onto x hx) (Filter.mem_of_superset (op.mem_nhds hx) fun y hy=>crossU hy)
  have nx : x≠0:=by
    intro zx;have zf:=centers.mp zx
    have eq:P x=H x:=all hx
    have z0 : F 0=0:=zx ▸ zf
    simp only [P,H,u,v,zx,z0,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_pow (by decide : 3≠0),mul_zero,zero_sub,sub_zero,neg_sq] at eq
    exact offset (by nlinarith [sq_nonneg C, sq_eq_zero_iff.mp eq])
  exact ⟨nx,fun zf=>nx (centers.mpr zf)⟩
end
end Ericksen.Variable
