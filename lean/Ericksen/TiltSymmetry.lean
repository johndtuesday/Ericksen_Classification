import Ericksen.TiltLevels

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Metric Local Compatibility Cartesian MeasureTheory
open scoped ContDiff

def axial : V → V := fun _ => basisVector 2

/-- A positive local solution of the scalar integrating-factor equation. -/
theorem positive_factor (β : ℝ → ℝ) (o : ℝ) (h : ∀ᶠ z in 𝓝 o,ContinuousAt β z) :
    ∃ L : ℝ → ℝ, (∀ z,0<L z) ∧ ∀ᶠ z in 𝓝 o, HasDerivAt L (-β z*L z) z := by
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp h
  let I := ball o r
  let φ := fun z => ∫ s in o..z, β s
  let L := fun z => Real.exp (-φ z)
  refine ⟨L,fun z => Real.exp_pos _,?_⟩
  filter_upwards [ball_mem_nhds o pr] with z hz
  have inI : uIcc o z ⊆ I := (convex_ball o r).ordConnected.uIcc_subset (mem_ball_self pr) hz
  have ct : ContinuousOn β I := fun x hx => (sub hx).continuousWithinAt
  have d : HasDerivAt φ (β z) z := intervalIntegral.integral_hasDerivAt_right
    (ct.mono inI).intervalIntegrable (ct.stronglyMeasurableAtFilter isOpen_ball z hz) (sub hz)
  simpa [L,mul_comm] using d.neg.exp

private theorem combo (X Y Z : V → V) (p q : V → ℝ) {x : V}
    (dY : DifferentiableAt ℝ Y x) (dZ : DifferentiableAt ℝ Z x)
    (dp : DifferentiableAt ℝ p x) (dq : DifferentiableAt ℝ q x) :
    bracket X (fun w => p w • Y w+q w • Z w) x =
      along X p x • Y x + along X q x • Z x + p x • bracket X Y x + q x • bracket X Z x := by
  change dir X (fun w => p w • Y w+q w • Z w) x-fderiv ℝ X x (_+_)=_
  rw [dir_add _ _ _ (dp.smul dY) (dq.smul dZ),dir_smul _ _ _ dp dY,dir_smul _ _ _ dq dZ,map_add,map_smul,map_smul]
  funext i; simp [dir,bracket,Pi.add_apply,Pi.smul_apply]; ring

private theorem oriented_bracket (θ : V → ℝ) {x : V} (d : DifferentiableAt ℝ θ x) :
    bracket (normal θ) (tangent θ) x=
      -along (normal θ) θ x • normal θ x-along (tangent θ) θ x • tangent θ x := by
  exact congrArg₂ Sub.sub (angle_frame_derivatives _ d _).2 (angle_frame_derivatives _ d _).1

/-- Orthogonality of W to (a,b) is the scalar commutator compatibility condition. -/
private theorem parallel_coefficients {a b r s da db : ℝ} (nz : a^2+b^2≠0)
    (comm : db*a-da*b= -r*a-s*b) :
    let β := (b*(db+r)+a*(da-s))/(a^2+b^2)
    db+r=β*b ∧ da-s=β*a := by
  dsimp only; constructor <;> field_simp [nz]
  · linear_combination a*comm
  · linear_combination -b*comm

def symmetryRate (A B R S : ℝ → ℝ) (z : ℝ) :=
  (B z*(deriv B z+R z)+A z*(deriv A z-S z))/(A z^2+B z^2)

def levelField (θ τ : V → ℝ) (A B L : ℝ → ℝ) (x : V) :=
  (-L (τ x)*B (τ x)) • normal θ x+(L (τ x)*A (τ x)) • tangent θ x

/-- The constructed field annihilates the tilt and has zero brackets with
both moving planar axes and with the vertical Cartesian translation. -/
theorem level_field_brackets (θ τ : V → ℝ) (A B R S L : ℝ → ℝ) {x : V}
    (hd : DifferentiableAt ℝ θ x) (reg : ContDiffAt ℝ 2 τ x)
    (dA : DifferentiableAt ℝ A (τ x)) (dB : DifferentiableAt ℝ B (τ x))
    (na : along (normal θ) τ =ᶠ[𝓝 x] A ∘ τ) (tb : along (tangent θ) τ =ᶠ[𝓝 x] B ∘ τ)
    (nz : A (τ x)^2+B (τ x)^2≠0)
    (nr : along (normal θ) θ x=R (τ x)) (ts : along (tangent θ) θ x=S (τ x))
    (zτ : along axial τ x=0) (zθ : along axial θ x=0)
    (dL : HasDerivAt L (-symmetryRate A B R S (τ x)*L (τ x)) (τ x)) :
    let K := levelField θ τ A B L
    along K τ x=0 ∧ bracket (normal θ) K x=0 ∧ bracket (tangent θ) K x=0 ∧ bracket axial K x=0 := by
  let n := normal θ; let t := tangent θ; let z := τ x
  let β := symmetryRate A B R S z
  let p := fun h => -L h*B h; let q := fun h => L h*A h
  have dτ := reg.differentiableAt (by norm_num)
  obtain ⟨dn,dt⟩ := angle_frame_diff θ hd
  have comm := angle_commutator θ τ hd reg
  rw [along_eq tb,along_eq na,along_profile _ dτ dB.hasDerivAt,along_profile _ dτ dA.hasDerivAt,
    nr,ts,na.self_of_nhds,tb.self_of_nhds] at comm
  obtain ⟨e₁,e₂⟩ := parallel_coefficients nz comm
  change deriv B z+R z=β*B z at e₁; change deriv A z-S z=β*A z at e₂
  have dp : HasDerivAt p (-( -β*L z)*B z+-L z*deriv B z) z := dL.neg.mul dB.hasDerivAt
  have dq : HasDerivAt q ((-β*L z)*A z+L z*deriv A z) z := dL.mul dA.hasDerivAt
  have p' : HasDerivAt p (L z*R z) z := by convert dp using 1; linear_combination L z*e₁
  have q' : HasDerivAt q (L z*S z) z := by convert dq using 1; linear_combination -L z*e₂
  have block (X : V → V) : bracket X (levelField θ τ A B L) x=
      ((L z*R z)*along X τ x) • n x+((L z*S z)*along X τ x) • t x+
      p z • bracket X n x+q z • bracket X t x := by
    change bracket X (fun w => (p ∘ τ) w • n w+(q ∘ τ) w • t w) x=_
    rw [combo X n t _ _ dn dt (p'.differentiableAt.comp x dτ) (q'.differentiableAt.comp x dτ),
      along_profile _ dτ p',along_profile _ dτ q']; rfl
  have nt : bracket n t x= -R z • n x-S z • t x := by rw [oriented_bracket _ hd,nr,ts]
  have tn : bracket t n x= -(bracket n t x) := by simp [bracket]
  have self (X : V → V) : bracket X X x=0 := sub_self _
  have zn : bracket axial n x=0 := by
    change dir axial n x-fderiv ℝ (fun _ : V => (basisVector 2 : V)) x (n x)=_
    rw [(angle_frame_derivatives θ hd axial).1,zθ]; simp
  have zt : bracket axial t x=0 := by
    change dir axial t x-fderiv ℝ (fun _ : V => (basisVector 2 : V)) x (t x)=_
    rw [(angle_frame_derivatives θ hd axial).2,zθ]; simp
  have av : along n τ x=A z := na.self_of_nhds
  have bv : along t τ x=B z := tb.self_of_nhds
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change fderiv ℝ τ x (p z • n x+q z • t x)=_
    rw [map_add,map_smul,map_smul]; change p z*along n τ x+q z*along t τ x=0
    rw [av,bv]; simp [p,q]; ring
  · rw [block n,av,self,nt]; funext i; simp [p,q,Pi.add_apply,Pi.smul_apply]; ring
  · rw [block t,bv,tn,nt,self]; funext i; simp [p,q,Pi.add_apply,Pi.smul_apply]; ring
  · rw [block axial,zτ,zn,zt]; simp

/-- The lift is horizontal and independent of the old axial translation wherever
the integrating factor is positive and the tilt is regular on the plane. -/
theorem level_field_independent (θ τ : V → ℝ) (A B L : ℝ → ℝ) (x : V)
    (pos : 0<L (τ x)) (reg : A (τ x)^2+B (τ x)^2≠0) :
    ∀ c : ℝ,levelField θ τ A B L x≠c • axial x := by
  intro c e
  have a := congrFun e 0; have b := congrFun e 1
  simp [levelField,normal,tangent,axial,basisVector,Pi.add_apply,Pi.smul_apply] at a b
  let z := τ x
  have p : L z*A z=0 := by
    calc L z*A z = L z*A z*((Real.cos (θ x))^2+(Real.sin (θ x))^2) := by rw [Real.cos_sq_add_sin_sq]; ring
         _ = 0 := by linear_combination -Real.sin (θ x)*a+Real.cos (θ x)*b
  have q : L z*B z=0 := by
    calc L z*B z = L z*B z*((Real.cos (θ x))^2+(Real.sin (θ x))^2) := by rw [Real.cos_sq_add_sin_sq]; ring
         _ = 0 := by linear_combination -Real.cos (θ x)*a-Real.sin (θ x)*b
  have az := (mul_eq_zero.mp p).resolve_left pos.ne'
  have bz := (mul_eq_zero.mp q).resolve_left pos.ne'
  apply reg; change A z^2+B z^2=0; rw [az,bz]; norm_num

end
end Ericksen.Tilt
