import Ericksen.SphericalOrbitAxes
import Ericksen.RegularLevelFactorization

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Tangents to a nonzero radius vector are exactly its instantaneous rotational
velocities. This formula chooses an angular velocity for each tangent. -/
theorem spherical_tangent_velocity {w v : V} (nz : w≠0) (tan : dot w v=0) :
    ∃ a : V,crossProduct a w=v := by
  have iden : crossProduct (crossProduct w v) w=dot w w • v-dot w v • w := by
    ext i;fin_cases i <;> simp [cross_apply,dot,dotProduct,Fin.sum_univ_three] <;> ring
  have nn : dot w w≠0:=fun h=>nz (dotProduct_self_eq_zero.mp h)
  refine ⟨(dot w w)⁻¹ • crossProduct w v,?_⟩
  rw [map_smul,LinearMap.smul_apply,iden,tan,zero_smul,sub_zero,smul_smul,inv_mul_cancel₀ nn,one_smul]

/-- The squared Cartesian radius has the expected derivative and is a smooth
regular local coordinate at every point distinct from the center. -/
theorem spherical_squared_radius (C : V) :
    let t := fun y : V=>dot (y-C) (y-C)
    ContDiff ℝ ∞ t ∧ (∀ y v : V,fderiv ℝ t y v=2*dot (y-C) v) ∧
      ∀ z : V,z≠C → invariantGradient t z≠0 := by
  let w:=fun y:V=>y-C
  have sw : ContDiff ℝ ∞ w:=contDiff_id.sub contDiff_const
  have jet (y : V) : HasFDerivAt w (ContinuousLinearMap.id ℝ V) y:=(hasFDerivAt_id y).sub_const _
  have dr (y v : V) := Ericksen.Tilt.dot_derivative (fun _=>v) w w (jet y).differentiableAt (jet y).differentiableAt
  have rate (y v : V) : fderiv ℝ (fun x=>dot (w x) (w x)) y v=2*dot (w y) v := by
    have h := dr y v
    change fderiv ℝ (fun x=>dot (w x) (w x)) y v=dot (fderiv ℝ w y v) (w y)+dot (w y) (fderiv ℝ w y v) at h
    rw [h,(jet y).fderiv,ContinuousLinearMap.id_apply,show dot v (w y)=dot (w y) v from dotProduct_comm ..];ring
  refine ⟨ContDiff.sum fun i _ => (contDiff_pi.mp sw i).mul (contDiff_pi.mp sw i),rate,?_⟩
  intro z nz h
  apply nz
  apply sub_eq_zero.mp
  ext i
  have e := congrFun h i
  change fderiv ℝ (fun x=>dot (w x) (w x)) z (basisVector i)=0 at e
  rw [rate] at e
  simpa [dot,dotProduct,basisVector,w] using (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- A smooth aligned map intertwining the three rotations is a single smooth
radial multiplier times the radius vector throughout a neighborhood. The factor
is smooth in squared radius, including at critical values of the multiplier. -/
theorem smooth_spherical_radial_factor {g : V → V} {z C : V} (nz : z≠C) (sg : ContDiffAt ℝ ∞ g z)
    (law : ∀ᶠ y in 𝓝 z,∀ a : V,fderiv ℝ g y (crossProduct a (y-C))=crossProduct a (g y)) :
    ∃ a : ℝ→ℝ,ContDiffAt ℝ ∞ a (dot (z-C) (z-C)) ∧
      ∀ᶠ y in 𝓝 z,g y=a (dot (y-C) (y-C)) • (y-C) := by
  let w:=fun y:V=>y-C
  let t:=fun y:V=>dot (w y) (w y)
  have wn : w z≠0:=sub_ne_zero.mpr nz
  obtain ⟨i,live⟩ : ∃ i,w z i≠0:=by by_contra! e;exact wn (funext e)
  have sw : ContDiff ℝ ∞ w:=contDiff_id.sub contDiff_const
  have away : ∀ᶠ y in 𝓝 z,w y i≠0:=(contDiff_pi.mp sw i).continuous.continuousAt.eventually_ne live
  let F:=fun y=>g y i / w y i
  have sf : ContDiffAt ℝ ∞ F z := (contDiffAt_pi.mp sg i).div (contDiff_pi.mp sw i).contDiffAt live
  have rep : ∀ᶠ y in 𝓝 z,g y=F y • w y := by
    filter_upwards [law,away] with y rot yi
    have nw : w y≠0:=fun h=>yi (congrFun h i)
    have ker : crossProduct (w y) (g y)=0 := by rw [←rot,show y-C=w y from rfl,cross_self,map_zero]
    obtain ⟨b,hb⟩ : ∃ b : ℝ,g y=b • w y := by
      by_contra! no
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' nw).2 fun b e=>no b e.symm)) ker
    have at_i := congrFun hb i
    have val : F y=b := (div_eq_iff yi).mpr at_i
    rw [val,hb]
  obtain ⟨st,jet,reg⟩:=spherical_squared_radius C
  have tan : ∀ᶠ y in 𝓝 z,∀ v : V,fderiv ℝ t y v=0 → fderiv ℝ F y v=0 := by
    filter_upwards [eventually_eventually_nhds.mpr rep,law,away,
      (sf.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with y near rot yi diff v hv
    have nz' : w y ≠ 0 :=fun h=>yi (congrFun h i)
    have perp : dot (w y) v=0 := (mul_eq_zero.mp ((jet y v).symm.trans hv)).resolve_left (by norm_num)
    obtain ⟨b,eq⟩:=spherical_tangent_velocity nz' perp
    have der := (diff.differentiableAt (by decide)).hasFDerivAt.smul ((hasFDerivAt_id y).sub_const C)
    have eqF : g =ᶠ[𝓝 y] fun x=>F x • w x:=near
    have read := DFunLike.congr_fun ((eqF.fderiv_eq (𝕜:=ℝ)).trans der.fderiv) v
    change fderiv ℝ g y v=F y • v+fderiv ℝ F y v • w y at read
    have angular := rot b
    rw [show y-C=w y from rfl,eq,near.self_of_nhds,map_smul,eq] at angular
    rw [angular] at read
    have vanish : fderiv ℝ F y v • w y=0 := by simpa using (add_left_cancel (show F y • v+0=F y • v+fderiv ℝ F y v • w y by simpa using read)).symm
    exact (smul_eq_zero.mp vanish).resolve_right nz'
  obtain ⟨a,sa,eq⟩:=regular_scalar_factor (z:=z) st.contDiffAt (reg z nz) sf tan
  exact ⟨a,sa,(rep.and eq).mono fun y h=>h.1.trans (by rw [h.2])⟩
end
end Ericksen.Variable
