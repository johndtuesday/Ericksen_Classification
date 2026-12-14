import Ericksen.ConeSphereConnection
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- Scaling the angular normal by the inverse of its measured length
rescales its Lie bracket and both differentiated curvature terms. -/
theorem cone_scaled_curvature {e : Fin 3→V→V} {v m : V→V} {K B : V→ℝ} {x : V} {t : ℝ}
    (pt : 0<t) (se : ∀ i,ContDiffAt ℝ 2 (e i) x) (sv : ContDiffAt ℝ 1 v x) (sm : ContDiffAt ℝ 1 m x)
    (dK : DifferentiableAt ℝ K x) (g : ∀ᶠ z in 𝓝 x,gram (fun i=>e i z) (fun _=>1))
    (rad : ∀ᶠ z in 𝓝 x,Tilt.dir v (e 0) z=e 1 z ∧ Tilt.dir m (e 0) z=t • e 2 z)
    (br : ∀ᶠ z in 𝓝 x,bracket v m z=K z • v z-B z • m z) :
    1= -(along v B x+(B x)^2)-(along m K x+(K x)^2)/t^2 := by
  let Y:=fun z=>t⁻¹ • m z;let a:=fun z=>t⁻¹*K z
  have sy : ContDiffAt ℝ 1 Y x:=contDiffAt_const.smul sm
  have eq:=cone_sphere_gauss (a:=a) (b:=B) se sv sy ((differentiableAt_const _).mul dK) g (by
    filter_upwards [rad] with z h
    exact ⟨h.1,by change fderiv ℝ (e 0) z (t⁻¹ • m z)=_;rw [map_smul,show fderiv ℝ (e 0) z (m z)=_ from h.2,smul_smul,inv_mul_cancel₀ pt.ne',one_smul]⟩) (by
    filter_upwards [br,sm.eventually (by decide)] with z h dm
    have d:=(dm.differentiableAt (by decide)).hasFDerivAt.const_smul t⁻¹
    change fderiv ℝ Y z (v z)-fderiv ℝ v z (t⁻¹ • m z)=_
    rw [show fderiv ℝ Y z=_ from d.fderiv,map_smul]
    change t⁻¹ • (fderiv ℝ m z (v z))-t⁻¹ • (fderiv ℝ v z (m z))=_
    rw [←smul_sub,show fderiv ℝ m z (v z)-fderiv ℝ v z (m z)=_ from h,smul_sub,smul_smul]
    rw [smul_comm (t⁻¹) (B z)])
  have jet : along Y a x=t⁻¹*(t⁻¹*along m K x):=by
    unfold along;rw [show fderiv ℝ a x=_ from (dK.hasFDerivAt.const_smul t⁻¹).fderiv]
    change t⁻¹*(fderiv ℝ K x (t⁻¹ • m x))=_
    rw [map_smul];rfl
  rw [jet] at eq;dsimp only [a] at eq
  convert eq using 1; ring

/-- The normalized radius and two developed tangent vectors form an
orthonormal triple when their measured lengths are r, one, and t. -/
theorem cone_scaled_gram {R U N : V} {r t : ℝ} (pr : 0<r) (pt : 0<t)
    (rr : dot R R=r^2) (uu : dot U U=1) (nn : dot N N=t^2)
    (ru : dot R U=0) (rn : dot R N=0) (nu : dot N U=0) :
    gram ![r⁻¹ • R,U,t⁻¹ • N] (fun _=>1) := by
  have ur : dot U R=0:=(dotProduct_comm ..).trans ru
  have nr : dot N R=0:=(dotProduct_comm ..).trans rn
  have un : dot U N=0:=(dotProduct_comm ..).trans nu
  change dotProduct R R=r^2 at rr
  change dotProduct U U=1 at uu
  change dotProduct N N=t^2 at nn
  change dotProduct R U=0 at ru
  change dotProduct R N=0 at rn
  change dotProduct N U=0 at nu
  change dotProduct U R=0 at ur
  change dotProduct N R=0 at nr
  change dotProduct U N=0 at un
  intro i j
  change dotProduct ((![r⁻¹ • R,U,t⁻¹ • N] : Fin 3→V) i) ((![r⁻¹ • R,U,t⁻¹ • N] : Fin 3→V) j)=_
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,smul_dotProduct,dotProduct_smul,rr,uu,nn,ru,rn,nu,ur,nr,un,pr.ne',pt.ne'] <;> try (field_simp; ring)

/-- Gauss' equation for a sphere read in one Euclidean development.
The radius vector and the two tangents are measured at the physical
point, without extending the local deformation to the unit sphere. -/
theorem cone_developed_curvature {R U N T n : V→V} {K B : V→ℝ} {c x : V} {t : ℝ}
    (pt : 0<t) (sR : ContDiffAt ℝ 2 R x) (sU : ContDiffAt ℝ 2 U x) (sN : ContDiffAt ℝ 2 N x)
    (sT : ContDiffAt ℝ 1 T x) (sn : ContDiffAt ℝ 1 n x) (dK : DifferentiableAt ℝ K x)
    (geom : ∀ᶠ q in 𝓝 x,let r:=coneRadius c q
      0<r ∧ dot (R q) (R q)=r^2 ∧ dot (U q) (U q)=1 ∧ dot (N q) (N q)=t^2 ∧
      dot (R q) (U q)=0 ∧ dot (R q) (N q)=0 ∧ dot (N q) (U q)=0 ∧
      dot (q-c) (T q)=0 ∧ dot (q-c) (n q)=0 ∧ Tilt.dir T R q=U q ∧ Tilt.dir n R q=N q)
    (br : ∀ᶠ q in 𝓝 x,let v:=fun z=>coneRadius c z • T z;let m:=fun z=>coneRadius c z • n z
      bracket v m q=K q • v q-B q • m q) :
    let v:=fun z=>coneRadius c z • T z;let m:=fun z=>coneRadius c z • n z
    1= -(along v B x+(B x)^2)-(along m K x+(K x)^2)/t^2 := by
  intro v m
  let r:=coneRadius c
  let e : Fin 3→V→V:=![fun q=>(r q)⁻¹ • R q,U,fun q=>t⁻¹ • N q]
  have pos : 0<r x:=geom.self_of_nhds.1
  have sr:=(Dilation.cone_radial_regular c x pos).1
  have se (i) : ContDiffAt ℝ 2 (e i) x:=by
    fin_cases i
    · exact (sr.inv pos.ne').smul sR
    · exact sU
    · exact contDiffAt_const.smul sN
  have gf : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1):=by
    filter_upwards [geom] with q h
    rcases h with ⟨p,rr,uu,nn,ru,rn,nu,_⟩
    have eq : (fun i=>e i q)=![(r q)⁻¹ • R q,U q,t⁻¹ • N q]:=by funext i;fin_cases i <;> rfl
    rw [eq];exact cone_scaled_gram p pt rr uu nn ru rn nu
  apply cone_scaled_curvature pt se ((sr.of_le (by decide : (1:WithTop ℕ∞)≤2)).smul sT) ((sr.of_le (by decide : (1:WithTop ℕ∞)≤2)).smul sn) dK gf _ br
  filter_upwards [geom,sR.eventually (by decide)] with q h reg
  rcases h with ⟨pos,_,_,_,_,_,_,rt,rn,dT,dn⟩
  have dr:=cone_radius_derivative pos
  have rate (Z : V→V) (h : dot (q-c) (Z q)=0) :
      Tilt.dir (fun y=>r y • Z y) (e 0) q=Tilt.dir Z R q:=by
    have j:=((hasDerivAt_inv pos.ne').comp_hasFDerivAt q dr).fderiv
    have zero : along Z (fun y=>(r y)⁻¹) q=0:=by
      change fderiv ℝ ((fun y : ℝ=>y⁻¹) ∘ coneRadius c) q (Z q)=0
      rw [j]; simp [axisForm_apply,h]
    change fderiv ℝ (fun y=>(r y)⁻¹ • R y) q (r q • Z q)=_
    rw [map_smul];change r q • Tilt.dir Z (fun y=>(r y)⁻¹ • R y) q=_
    rw [Tilt.dir_smul _ _ _ (dr.differentiableAt.inv pos.ne') (reg.differentiableAt (by decide)),zero,zero_smul,add_zero,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  exact ⟨(rate T rt).trans dT,(rate n rn).trans (dn.trans (by change N q=t • (t⁻¹ • N q);rw [smul_smul,mul_inv_cancel₀ pt.ne',one_smul]))⟩

end
end Ericksen.Repeated
