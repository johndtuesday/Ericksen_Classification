import Ericksen.DoubleQuadraticLapse
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
noncomputable section

/-- Only the B/B alternative can satisfy all mixed coefficients and
profile signs on a physical square. Consequently the actual lapse is
constant across its central leaf near the mark. -/
theorem active_shear_square_lapse {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (n₁ : d₁≠0) (n₂ : d₂≠0) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) :
    ∀ᶠ t in 𝓝 s,t 0=s 0 → Real.exp (u t)=Real.exp (u s) := by
  let a:=d₃-d₁
  let b:=d₃-d₂
  let ε:=shearOrientation (pd 2 P s)
  let η:=shearOrientation (pd 1 Q s)
  let cx:=4*η*b₁
  let cy:= -4*ε*b^2*b₁/a^2
  let A:=2*b*η/d₁
  let B:=2*b*ε/d₂
  let C:=(d₁-d₂)*b^2/(d₂*a^2)
  let D:= -((d₁-d₂)/d₁)
  obtain ⟨⟨m,n,h,k,px⟩,⟨m',n',h',k',py⟩⟩:=measured_quadratic_profiles n₁ n₂ d12 d31 d32 square
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr square.radius,square.radius⟩
  have center : leafRectangleMap s (0,0)=s:=by simp [leafRectangleMap]
  have orig:=square.onSquare 0 hz 0 hz
  have pp:=signed_shear_root (center ▸ orig.2.2.2.1)
  have qq:=signed_shear_root (center ▸ orig.2.2.2.2.1)
  have en : ε≠0:=by dsimp [ε,shearOrientation];split <;> norm_num
  have nn : η≠0:=by dsimp [η,shearOrientation];split <;> norm_num
  have an : a≠0:=sub_ne_zero.mpr d31
  have bn : b≠0:=sub_ne_zero.mpr d32
  have na : A≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero bn) nn) n₁
  have nb : B≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero bn) en) n₂
  have hcoef:=quadratic_mixed_coefficients (A:=A) (B:=B) (C:=C) (D:=D) square.radius px py (fun x hx y hy=>by
    have g:=(square.onSquare x hx y hy).2.2.2.2.2.2.2.2
    simpa only [A,B,C,D,separatedGaussAt,sub_eq_add_neg,neg_mul,a,b,ε,η] using g)
  obtain ⟨ncx,types⟩:=profile_parameter_cases square.radius px
  obtain ⟨ncy,types'⟩:=profile_parameter_cases square.radius py
  have same : m=0 ∧ m'=0 := by
    rcases types with ⟨_,mn,_,kv⟩|⟨mz,_,_,kv⟩ <;> rcases types' with ⟨_,mn',_,kv'⟩|⟨mz',_,_,kv'⟩
    · exfalso
      have xpos:=((px 0 hz).2.2.2.2.2.2.1)
      have ypos:=((py 0 hz).2.2.2.2.2.2.1)
      have sx:=(shear_profile_alternatives square.radius px).2.2 0 hz
      have sy:=(shear_profile_alternatives square.radius py).2.2 0 hz
      have z0 : signedShiftX s P Q 0=ε/2*shearRoot (pd 1 Q s):=by simp [signedShiftX,xShearRoot,leafRectangleMap,ε]
      have w0 : signedShiftY s P Q a b 0=η*a/(2*b)*shearRoot (pd 2 P s):=by simp [signedShiftY,yShearRoot,leafRectangleMap,η]
      have nz : n=0:=by assumption
      have nz' : n'=0:=by assumption
      simp only [nz,zero_mul,add_zero,z0] at xpos
      simp only [nz',zero_mul,add_zero,w0] at ypos
      change _=m'*signedShiftY s P Q a b 0 at ypos
      rw [w0] at ypos
      rw [z0] at sx;rw [w0] at sy
      apply paired_linear_sign_impossible (m:=m) (k:=m') an bn pp.2.2.1 qq.2.2.1 pp.1 qq.1
        (xpos ▸ sq_pos_of_pos (px 0 hz).1) (ypos ▸ sq_pos_of_pos (py 0 hz).1) sx sy
      have e:=hcoef.1
      rw [kv] at e
      change 2*b*η/d₁*(2*(4*η*b₁)/(3*m))+ -((d₁-d₂)/d₁)*m'=0 at e
      have gap : b-a=d₁-d₂:=by dsimp [a,b];ring
      rw [gap]
      have ns : η^2=1:=qq.2.2.1
      linear_combination (norm := (field_simp [mn,n₁];ring)) -(3*m*d₁)*e+16*b*b₁*ns
    · exfalso;have cut:=hcoef.1
      rw [kv,mz',mul_zero,add_zero] at cut
      exact (mul_ne_zero na (div_ne_zero (mul_ne_zero two_ne_zero ncx) (mul_ne_zero (by norm_num) mn))) cut
    · exfalso;have cut:=hcoef.2
      rw [kv',mz,mul_zero,add_zero] at cut
      exact (mul_ne_zero nb (div_ne_zero (mul_ne_zero two_ne_zero ncy) (mul_ne_zero (by norm_num) mn'))) cut
    · exact ⟨mz,mz'⟩
  apply double_quadratic_constant_lapse (n:=n) (l:=n') square
  · intro x hx;simpa only [same.1,zero_mul,zero_add] using (px x hx).2.2.2.2.2.2.1
  · intro y hy;simpa only [same.2,zero_mul,zero_add] using (py y hy).2.2.2.2.2.2.1

/-- Appendix D.2 in the shared chart. At a mark of two actual smooth
metric developments with positive distinct spectrum, at least one of
the two complementary shift derivatives vanishes. The proof uses only
a single leaf for the final constant-lapse contradiction. -/
theorem paired_development_shear_exclusion {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) :
    pd 2 P F.base.coords=0 ∨ pd 1 Q F.base.coords=0 := by
  by_contra! both
  have normal := (law.and (shared_pair_curvature base p₁ p₂ p₃ law)).mono fun y ⟨h,cv⟩=>
    measured_pair_normal_logs (h.1.of_le (by decide)) (h.2.1.of_le (by decide)) (h.2.2.1.of_le (by decide))
      (h.2.2.2.1.of_le (by decide)) p₁.ne' p₂.ne' cv
  obtain ⟨s,r,a₀,a₁,b₀,b₁,sq⟩:=physical_separated_gauss base p₁ p₂ p₃ d12 d31 d32 law both.1 both.2
    (U:={t|pairedNormalLogAt u v P Q d₁ d₂ d₃ t}) normal
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr sq.radius,sq.radius⟩
  have h:=sq.onSquare 0 hz 0 hz
  have zero : leafRectangleMap s (0,0)=s:=by simp [leafRectangleMap]
  rw [zero] at h
  have flat:=active_shear_square_lapse p₁.ne' p₂.ne' d12 d31 d32 sq
  have cut:=constant_slice_excludes_shears p₁ p₂ d12 h.1 (h.2.1.1.of_le (by decide)) flat
  exact h.2.2.2.1 cut.1
end
end Ericksen.OneTwist
