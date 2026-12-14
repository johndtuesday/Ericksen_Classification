import Ericksen.PrincipalSurfaceCodazzi

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix
variable {U : Set P} {X : P→V} {e : Fin 3→P→V} {h : Fin 2→P→ℝ} {k : Fin 2→ℝ}

/-- Each unit principal tangent has purely normal derivative along its own
coordinate line. Its coefficient is the signed curvature times the actual
positive coordinate speed. -/
theorem principal_net_tangent_rate (a : ConstantPrincipalNet U X e h k) (op : IsOpen U)
    {z : P} (hz : z∈U) (diff : k 0≠k 1) (i : Fin 2) :
    surfacePartial i (e i.castSucc) z=(k i*h i z) • e 2 z := by
  let j : Fin 2:=1-i
  have neq : k i≠k j:=by fin_cases i <;> first | exact diff | exact diff.symm
  have cross:= (principal_net_cross_rates a op hz neq).2
  have s:=principal_net_frame_skew a op hz i i.castSucc i.castSucc
  rw [show dot (e i.castSucc z) (surfacePartial i (e i.castSucc) z)=
    dot (surfacePartial i (e i.castSucc) z) (e i.castSucc z) from dotProduct_comm ..] at s
  have self : dot (surfacePartial i (e i.castSucc) z) (e i.castSucc z)=0:=by linarith
  have other:=principal_net_frame_skew a op hz i i.castSucc j.castSucc
  rw [cross,show dot (e i.castSucc z) 0=0 from dotProduct_zero _] at other
  have norm:=principal_net_frame_skew a op hz i i.castSucc 2
  rw [a.shape i z hz,a.tangent i z hz] at norm
  have unit : dotProduct (e i.castSucc z) (e i.castSucc z)=1:=by simpa using a.unit z hz i.castSucc i.castSucc
  change _+dotProduct _ (_ • (_ • _))=0 at norm
  rw [dotProduct_smul,dotProduct_smul,unit] at norm
  simp only [smul_eq_mul,mul_one] at norm
  have normal : dot (surfacePartial i (e i.castSucc) z) (e 2 z)=k i*h i z:=by linarith
  have resolution:=Ericksen.Repeated.ruling_frame_expansion (a.unit z hz) (surfacePartial i (e i.castSucc) z)
  rw [normal] at resolution
  have crossDot : dot (surfacePartial i (e i.castSucc) z) (e j.castSucc z)=0:=by simpa only [add_zero] using other
  fin_cases i
  · change dot (surfacePartial 0 (e 0) z) (e 0 z)=0 at self
    change dot (surfacePartial 0 (e 0) z) (e 1 z)=0 at crossDot
    change (surfacePartial 0 (e 0) z)=dot (surfacePartial 0 (e 0) z) (e 0 z) • e 0 z+dot (surfacePartial 0 (e 0) z) (e 1 z) • e 1 z+(k 0*h 0 z) • e 2 z at resolution
    rw [self,crossDot] at resolution
    simpa only [zero_smul,zero_add] using resolution
  · change dot (surfacePartial 1 (e 1) z) (e 1 z)=0 at self
    change dot (surfacePartial 1 (e 1) z) (e 0 z)=0 at crossDot
    change (surfacePartial 1 (e 1) z)=dot (surfacePartial 1 (e 1) z) (e 0 z) • e 0 z+dot (surfacePartial 1 (e 1) z) (e 1 z) • e 1 z+(k 1*h 1 z) • e 2 z at resolution
    rw [self,crossDot] at resolution
    simpa only [zero_smul,zero_add] using resolution

/-- Flat ambient space and two distinct constant principal curvatures force their
product to vanish, obtained by commuting the actual second derivatives of the
first unit tangent field. -/
theorem principal_net_gauss_zero (a : ConstantPrincipalNet U X e h k) (op : IsOpen U)
    {z : P} (hz : z∈U) (diff : k 0≠k 1) : k 0*k 1=0 := by
  have law : surfacePartial 0 (e 0) =ᶠ[𝓝 z] fun x=>(k 0*h 0 x) • e 2 x:=
    Filter.mem_of_superset (op.mem_nhds hz) fun x hx=>principal_net_tangent_rate a op hx diff 0
  have cross : surfacePartial 1 (e 0) =ᶠ[𝓝 z] fun _=>0:=
    Filter.mem_of_superset (op.mem_nhds hz) fun x hx=>(principal_net_cross_rates a op hx diff.symm).2
  have comm:=surface_partial_commute (a.frame 0 z hz) 1 0
  have d0 : surfacePartial 0 (surfacePartial 1 (e 0)) z=0:=by
    unfold surfacePartial at cross ⊢;rw [cross.fderiv_eq,fderiv_const];rfl
  rw [d0] at comm
  have d1:=DFunLike.congr_fun (law.fderiv_eq (𝕜:=ℝ)) (basisVector (1:Fin 2))
  change surfacePartial 1 (surfacePartial 0 (e 0)) z=surfacePartial 1 (fun x=>(k 0*h 0 x) • e 2 x) z at d1
  rw [d1,surface_partial_smul ((a.speed 0 z hz).1.const_mul (k 0))
    ((a.frame 2 z hz).differentiableAt (by decide))] at comm
  have dz : surfacePartial 1 (fun x=>k 0*h 0 x) z=0:=by
    unfold surfacePartial;rw [((a.speed 0 z hz).1.hasFDerivAt.const_mul (k 0)).fderiv]
    change k 0*surfacePartial 1 (h 0) z=0
    rw [(principal_net_cross_rates a op hz diff.symm).1,mul_zero]
  rw [dz,zero_smul,zero_add,a.shape 1 z hz,a.tangent 1 z hz,smul_smul,smul_smul] at comm
  have unit : dot (e 1 z) (e 1 z)=1:=by simpa using a.unit z hz 1 1
  have nz : e 1 z≠0:=by intro bad;rw [bad,show dot (0:V) 0=0 from zero_dotProduct _] at unit;norm_num at unit
  have val:=(smul_eq_zero.mp comm).resolve_right nz
  simpa only [mul_eq_zero,neg_eq_zero,(a.speed 0 z hz).2.ne',(a.speed 1 z hz).2.ne',or_false] using val

end
end Ericksen.Variable
