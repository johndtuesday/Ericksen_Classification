import Ericksen.ConstantTilt

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Compatibility Cartesian
open scoped ContDiff

/-- The quotient plane is horizontal in translation-adapted Cartesian coordinates. -/
def normal (θ : V → ℝ) (x : V) : V := ![Real.cos (θ x), Real.sin (θ x), 0]
def tangent (θ : V → ℝ) (x : V) : V := ![-Real.sin (θ x), Real.cos (θ x), 0]

def dir (X f : V → V) (x : V) := fderiv ℝ f x (X x)

theorem angle_frame_diff (θ : V → ℝ) {x : V} (hd : DifferentiableAt ℝ θ x) :
    DifferentiableAt ℝ (normal θ) x ∧ DifferentiableAt ℝ (tangent θ) x := by
  constructor <;> apply differentiableAt_pi.mpr <;> intro i <;> fin_cases i
  all_goals first | exact hd.cos | exact hd.sin | exact hd.sin.neg | exact differentiableAt_const _

theorem angle_frame_derivatives (θ : V → ℝ) {x : V} (hd : DifferentiableAt ℝ θ x) (X : V → V) :
    dir X (normal θ) x = along X θ x • tangent θ x ∧
    dir X (tangent θ) x = -along X θ x • normal θ x := by
  obtain ⟨dn,dt⟩ := angle_frame_diff θ hd
  have comp (Y : V → V) (dy : DifferentiableAt ℝ Y x) (i : Fin 3) :
      dir X Y x i=fderiv ℝ (fun z => Y z i) x (X x) :=
    (DFunLike.congr_fun ((hasFDerivAt_pi'.mp dy.hasFDerivAt i).fderiv) _).symm
  constructor <;> funext i
  · rw [comp _ dn]; fin_cases i <;> simp [normal,tangent,along,hd.hasFDerivAt.cos.fderiv,hd.hasFDerivAt.sin.fderiv,mul_comm]
  · rw [comp _ dt]; fin_cases i <;> simp [normal,tangent,along,hd.hasFDerivAt.cos.fderiv,hd.hasFDerivAt.sin.fderiv,fderiv_neg,mul_comm]

theorem angle_frame_gram (θ : V → ℝ) (x : V) :
    dot (normal θ x) (normal θ x)=1 ∧ dot (tangent θ x) (tangent θ x)=1 ∧
    dot (normal θ x) (tangent θ x)=0 := by
  have h := Real.sin_sq_add_cos_sq (θ x)
  constructor
  · simp [normal,dot,Fin.sum_univ_three]; nlinarith
  constructor <;> simp [normal,tangent,dot,Fin.sum_univ_three] <;> nlinarith

theorem angle_commutator (θ f : V → ℝ) {x : V} (hd : DifferentiableAt ℝ θ x)
    (reg : ContDiffAt ℝ 2 f x) :
    along (normal θ) (along (tangent θ) f) x-along (tangent θ) (along (normal θ) f) x =
    -(along (normal θ) θ x)*along (normal θ) f x-(along (tangent θ) θ x)*along (tangent θ) f x := by
  let n := normal θ; let t := tangent θ
  obtain ⟨dn,dt⟩ := angle_frame_diff θ hd
  rw [commutes_on_scalar _ _ _ _ reg dn dt]
  change fderiv ℝ f x (dir n t x-dir t n x)=_
  rw [(angle_frame_derivatives θ hd n).2,(angle_frame_derivatives θ hd t).1,map_sub,map_smul,map_smul]; rfl

theorem along_eq {X : V → V} {f g : V → ℝ} {x : V} (h : f =ᶠ[𝓝 x] g) :
    along X f x=along X g x := DFunLike.congr_fun h.fderiv_eq _

theorem along_product (X : V → V) {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : along X (fun z => f z*g z) x =
    f x*along X g x+g x*along X f x := by simp [along,fderiv_mul hf hg]

theorem along_profile (X : V → V) {τ : V → ℝ} {h : ℝ → ℝ} {x : V} {v : ℝ}
    (d : DifferentiableAt ℝ τ x) (dh : HasDerivAt h v (τ x)) :
    along X (h ∘ τ) x=v*along X τ x := by
  simp [along,(dh.comp_hasFDerivAt x d.hasFDerivAt).fderiv]

/-- Symmetry of the shear Hessian fixes the first connection coefficient. -/
theorem shear_connection (θ ψ τ : V → ℝ) {x : V} (dθ : DifferentiableAt ℝ θ x)
    (sm : ContDiffAt ℝ 2 ψ x)
    (hn : along (normal θ) ψ =ᶠ[𝓝 x] τ)
    (ht : along (tangent θ) ψ =ᶠ[𝓝 x] fun _ => 0) :
    along (tangent θ) τ x=along (normal θ) θ x*τ x := by
  have eq := angle_commutator θ ψ dθ sm
  rw [along_eq ht,along_eq hn,hn.self_of_nhds,ht.self_of_nhds] at eq
  rw [show along (normal θ) (fun _ => (0:ℝ)) x=0 by simp [along]] at eq
  simp only [mul_zero,sub_zero,zero_sub,neg_mul,neg_inj] at eq
  exact eq

/-- The commutator on τ and on the angle yields both second-order frame equations.
The latter is the flat-plane identity used in place of a separate Bochner assumption. -/
theorem tilt_frame_equations (θ τ : V → ℝ) (P : ℝ) {x : V}
    (dθ : ContDiffAt ℝ 2 θ x) (dτ : ContDiffAt ℝ 2 τ x)
    (hτ : τ x≠0)
    (curl : along (tangent θ) τ =ᶠ[𝓝 x] fun z => τ z*along (normal θ) θ z)
    (lap : along (normal θ) τ =ᶠ[𝓝 x] fun z => P-τ z*along (tangent θ) θ z) :
    let n := normal θ; let t := tangent θ; let a := along n τ; let b := along t τ
    along n b x-along t a x= -P*b x/τ x ∧
    along n a x+along t b x=(P^2-3*P*a x+2*(a x^2+b x^2))/τ x := by
  let n := normal θ; let t := tangent θ; let a := along n τ; let b := along t τ
  let r := along n θ; let s := along t θ
  have d := dθ.differentiableAt (by norm_num)
  have dd := dτ.differentiableAt (by norm_num)
  obtain ⟨dn,dt⟩ := angle_frame_diff θ d
  have df := (dθ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dr : DifferentiableAt ℝ r x := df.clm_apply dn
  have ds : DifferentiableAt ℝ s x := df.clm_apply dt
  have br : b x=τ x*r x := curl.self_of_nhds
  have as' : a x=P-τ x*s x := lap.self_of_nhds
  have comm : along n b x-along t a x= -r x*a x-s x*b x := angle_commutator θ τ d dτ
  have flat : along n s x-along t r x= -r x*r x-s x*s x := angle_commutator θ θ d dθ
  have tb : along t b x=τ x*along t r x+r x*b x :=
    (along_eq curl).trans (along_product _ dd dr)
  have na : along n a x= -(τ x*along n s x+s x*a x) := by
    rw [along_eq lap]; change fderiv ℝ (fun z => P-τ z*s z) x (n x)=_
    rw [fderiv_const_sub P]
    exact congrArg Neg.neg (along_product n dd ds)
  change along n b x-along t a x= -P*b x/τ x ∧ along n a x+along t b x=(P^2-3*P*a x+2*(a x^2+b x^2))/τ x
  constructor
  · rw [eq_div_iff hτ,comm,br,as']; ring
  · rw [eq_div_iff hτ,na,tb,as',br]
    linear_combination -(τ x)^2 * flat

end
end Ericksen.Tilt
