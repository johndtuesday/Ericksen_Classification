import Ericksen.PolarTubeProjector

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Uniform similarity coordinates for both polar ends of a fixed positive axial slab.
The colatitude error is at most π u/(2l). The unwrapped longitude is exactly φ-ωt. -/
theorem polar_slab_coordinates {l h e : ℝ} (pl : 0<l) (pole : e=0 ∨ e=Real.pi)
    (u z φ ω : ℝ) (pu : 0<u) (thin : u≤1) (ax : z∈Icc l h) :
    ∃ (s : shellStrip) (t : ℝ), |t|≤max |Real.log l| |Real.log (h+1)| ∧
      |s.val.1-e|≤(Real.pi/(2*l))*u ∧ s.val.2+ω*t=φ ∧
      Real.exp t*Real.sin s.val.1=u ∧ Real.exp t*Real.cos s.val.1=Real.cos e*z := by
  let R:=Real.sqrt (u^2+z^2)
  have pz:=pl.trans_le ax.1
  have pr : 0<R:=Real.sqrt_pos.mpr (by positivity)
  have sq : R^2=u^2+z^2:=Real.sq_sqrt (by positivity)
  have zr : z<R:=by nlinarith [sq_pos_of_pos pu]
  have sum : R≤u+z:=by nlinarith [mul_nonneg pu.le pz.le,show 0<u+z by positivity]
  have upper : R≤h+1:=by linarith [ax.2]
  let θ:=Real.arccos (z/R)
  have rat : 0<z/R:=div_pos pz pr
  have below : z/R<1:=(div_lt_one pr).mpr zr
  have θp : 0<θ:=Real.arccos_pos.mpr below
  have θh : θ<Real.pi/2:=Real.arccos_lt_pi_div_two.mpr rat
  have θπ : θ<Real.pi:=by linarith [Real.pi_pos]
  have cosθ : Real.cos θ=z/R:=Real.cos_arccos (by linarith) below.le
  have cz : R*Real.cos θ=z:=by rw [cosθ];field_simp
  have su : R*Real.sin θ=u:=by
    have sinp:=Real.sin_pos_of_pos_of_lt_pi θp θπ
    apply (sq_eq_sq₀ (mul_nonneg pr.le sinp.le) pu.le).mp
    have eq : (R*Real.sin θ)^2+(R*Real.cos θ)^2=R^2:=by
      rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
    rw [cz,sq] at eq
    linarith
  have angle : θ≤Real.pi/(2*l)*u:=by
    have ch:=Real.mul_le_sin θp.le θh.le
    have z1 : l*(2/Real.pi*θ)≤R*Real.sin θ:=mul_le_mul (ax.1.trans zr.le) ch (by positivity) pr.le
    rw [su] at z1
    have tmp : θ*(2*l)≤Real.pi*u:=by
      have hh:=mul_le_mul_of_nonneg_left z1 Real.pi_pos.le
      field_simp at hh
      nlinarith only [hh]
    apply (le_div_iff₀ (by positivity : 0<2*l)).mpr at tmp
    convert tmp using 1;ring
  have tim : |Real.log R|≤max |Real.log l| |Real.log (h+1)|:=by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans (Real.log_le_log pl (ax.1.trans zr.le))),
      (Real.log_le_log pr upper).trans ((le_abs_self _).trans (le_max_right ..))⟩
  rcases pole with rfl|rfl
  · refine ⟨⟨(θ,φ-ω*Real.log R),⟨⟨θp,θπ⟩,mem_univ _⟩⟩,Real.log R,tim,?_,by dsimp;ring,?_,?_⟩
    · simpa [abs_of_pos θp] using angle
    · simpa [Real.exp_log pr] using su
    · simpa [Real.exp_log pr] using cz
  · refine ⟨⟨(Real.pi-θ,φ-ω*Real.log R),⟨⟨sub_pos.mpr θπ,sub_lt_self _ θp⟩,mem_univ _⟩⟩,Real.log R,tim,?_,by dsimp;ring,?_,?_⟩
    · simpa [abs_of_pos θp] using angle
    · simpa [Real.exp_log pr,Real.sin_pi_sub] using su
    · simpa [Real.exp_log pr,Real.cos_pi_sub] using congrArg Neg.neg cz

/-- The finite transported shell mark is the Cartesian point with the prescribed physical
radius, unwrapped azimuth and signed height in the spin-adapted ruler. -/
theorem polar_slab_cartesian_mark (c : MaterialCircleBand) (src : c.sourceCenter=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (ω : ℝ) (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (s : shellStrip) (t u z φ : ℝ) (rad : Real.exp t*Real.sin s.val.1=u)
    (height : Real.exp t*Real.cos s.val.1=z) (ang : s.val.2+ω*t=φ) :
    properRay c.material 0 (materialShellMark c.sourceCenter U 1 s) t=U.mulVec (cyl u φ z) := by
  have ray:=spin_chart_time_add c.material 0 U ω 0 t s.val (src ▸ c.source_zero) ort det spin
  rw [spin_shell_zero,add_zero] at ray
  change properRay c.material 0 (regularShellMark c.sourceCenter U s.val) t=_
  rw [src,ray]
  simp [spinShellChart,rad,height,ang]

end
end Ericksen.Plane.Dilation
