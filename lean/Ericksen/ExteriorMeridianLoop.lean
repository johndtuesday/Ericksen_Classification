import Ericksen.ExteriorCircleReadings

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian

/-- A target-normalized physical circle through a prescribed exterior label.
Its original target radius is the dilation length. Normalized arclength is
used for the parameter, including for the local marked-circle identity. -/
theorem exterior_meridian_loop {t q y} (m : PhysicalMeridian t q y) {r : ℝ} (u : Domain r)
    (pa : 0<u.val 0) (clear : r<(u.val 0)/2) :
    let a:=u.val 0
    let R:=(1/4:ℝ)
    ∃ p : ℝ → Domain r,p 0=u ∧ Continuous p ∧ Function.Periodic p (2*Real.pi*R) ∧
      let γ:=fun x=>a⁻¹ • meridianMark m (p x)
      (∀ x,orbitRadiusSq (scaledScrew t a) (a⁻¹ • q) (γ x)∈Icc ((1/2:ℝ)^2) (1:ℝ)) ∧
      ∀ x,(fun h=>γ (x+h))=markedMeridianCircle (scaledScrew t a) (a⁻¹ • q) (γ x) R (x/R) := by
  let a:=u.val 0
  let R:=(1/4:ℝ)
  let b (x:ℝ):=3/4+R*Real.cos (x/R)
  let z (x:ℝ):=u.val 1+a*(R*Real.sin (x/R))
  have bounds x : 1/2≤b x ∧ b x≤1:=by
    dsimp [b,R]; constructor <;> linarith [Real.neg_one_le_cos (x/(1/4)),Real.cos_le_one (x/(1/4))]
  let p (x:ℝ) : Domain r:=⟨![a*b x,z x],by
    change r<a*b x
    exact clear.trans_le (by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (bounds x).1 pa.le)⟩
  have at0 : p 0=u:=by
    apply Subtype.ext; funext i; fin_cases i <;> simp [p,b,z,R,a] <;> ring
  have ct : Continuous p:=by
    apply Continuous.subtype_mk
    apply continuous_pi; intro i; fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    all_goals dsimp [b,z]; fun_prop
  have shift x : (x+2*Real.pi*R)/R=x/R+2*Real.pi:=by dsimp [R]; ring
  have per : Function.Periodic p (2*Real.pi*R):=by
    intro x; apply Subtype.ext; simp only [p,b,z,shift,Real.cos_add_two_pi,Real.sin_add_two_pi]
  let γ (x:ℝ):=a⁻¹ • meridianMark m (p x)
  let U:=m.basis (basisVector 0)
  let W:=m.basis (basisVector 1)
  have proj x : foot (scaledScrew t a).spin (γ x-a⁻¹ • q)=b x • U:=by
    change foot t.spin (a⁻¹ • m.atCoord (a*b x) (z x)-a⁻¹ • q)=_
    rw [←smul_sub,map_smul]; unfold PhysicalMeridian.atCoord
    rw [m.projection,smul_smul,inv_mul_cancel_left₀ pa.ne']
  have readings x : meridianRadial (scaledScrew t a) (a⁻¹ • q) (γ x)=U ∧
      orbitRadiusSq (scaledScrew t a) (a⁻¹ • q) (γ x)=(b x)^2:=by
    unfold meridianRadial orbitRadiusSq; rw [proj]
    exact unit_radial_multiple m.radialUnit (lt_of_lt_of_le (by norm_num) (bounds x).1)
  let o:=a⁻¹ • m.origin+(3/4:ℝ) • U+(a⁻¹*(u.val 1)) • W
  have na : a≠0:=pa.ne'
  have expand x : γ x=o+(R*Real.cos (x/R)) • U+(R*Real.sin (x/R)) • W:=by
    change a⁻¹ • (m.origin+(a*b x) • U+z x • W)=_
    simp only [z,b,o,smul_add,smul_smul,mul_add,inv_mul_cancel_left₀ na,add_smul]
    abel
  refine ⟨p,at0,ct,per,fun x=>?_,fun x=>?_⟩
  · change orbitRadiusSq _ _ (γ x)∈_
    rw [(readings x).2]
    exact ⟨pow_le_pow_left₀ (by norm_num) (bounds x).1 2,
      (pow_le_pow_left₀ ((by norm_num : (0:ℝ)≤1/2).trans (bounds x).1) (bounds x).2 2).trans_eq (one_pow 2)⟩
  · change (fun h=>γ (x+h))=markedMeridianCircle _ _ (γ x) R (x/R)
    funext h
    change γ (x+h)=markedMeridianCircle (scaledScrew t a) (a⁻¹ • q) (γ x) R (x/R) h
    unfold markedMeridianCircle
    rw [(readings x).1,show unitDirection (scaledScrew t a).spin=W from m.axial]
    simp only [meridianCircle,expand,add_div]; abel

end
end Ericksen.Plane.ScrewExterior
