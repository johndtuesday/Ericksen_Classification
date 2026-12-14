import Ericksen.ProfileCoefficientComparison
namespace Ericksen.OneTwist
open Filter Topology Set Polynomial Ericksen.Local Ericksen.Plane
noncomputable section

/-- Row A of the one-variable table: linear shear square and quadratic
curvature, with the printed factor 2/3 in the affine-factor square. -/
def shearProfileA (f z T : ℝ → ℝ) (c r : ℝ) : Prop :=
  ∃ m : ℝ,m≠0 ∧ ∀ x∈Ioo (-r) r,f x^2=m*z x ∧ shearCurvatureProfile f z x=2*c/(3*m)*z x^2 ∧
    T x^2=2*c/3*f x*z x

/-- Row B of the table: quadratic shear square, zero curvature, and the
corresponding affine-factor square. -/
def shearProfileB (f z T : ℝ → ℝ) (c r : ℝ) : Prop :=
  ∃ n : ℝ,n≠0 ∧ ∀ x∈Ioo (-r) r,f x^2=n*z x^2 ∧ shearCurvatureProfile f z x=0 ∧ T x^2=c*f x*z x

/-- The two alternatives and the sign conclusion hold at every point
of the interval, including points excluded during rational division. -/
theorem shear_profile_alternatives {f z T : ℝ → ℝ} {m n u v c r : ℝ} (hr : 0<r)
    (p : oneVariableProfile f z T m n u v c r) :
    (shearProfileA f z T c r ∨ shearProfileB f z T c r) ∧ c≠0 ∧ ∀ x∈Ioo (-r) r,0<c*z x := by
  obtain ⟨nc,alt⟩:=profile_parameter_cases hr p
  have choices : shearProfileA f z T c r ∨ shearProfileB f z T c r := by
    rcases alt with ⟨rfl,mn,rfl,rfl⟩|⟨rfl,nn,rfl,rfl⟩
    · left;refine ⟨m,mn,fun x hx=>?_⟩
      obtain ⟨_,_,_,_,_,_,sq,curve⟩:=p x hx
      have N:=(measured_rational_profile p hx).2.2.2
      simp only [profileDenominator,profileSlope,profileNumerator,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,
        eval_ofNat,zero_mul,mul_zero,zero_pow (by decide : 2≠0),add_zero,zero_add] at N sq curve
      refine ⟨sq,curve,?_⟩
      linear_combination (norm := (field_simp [mn];ring)) N/m^2
    · right;refine ⟨n,nn,fun x hx=>?_⟩
      obtain ⟨_,zn,_,_,_,_,sq,curve⟩:=p x hx
      have N:=(measured_rational_profile p hx).2.2.2
      simp only [profileDenominator,profileSlope,profileNumerator,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,
        eval_ofNat,zero_mul,mul_zero,zero_pow (by decide : 2≠0),add_zero,zero_add,sub_zero] at N sq curve
      refine ⟨sq,curve,?_⟩
      linear_combination (norm := (field_simp [nn,zn];ring)) N/(8*n^2*(z x)^2)
  refine ⟨choices,nc,fun x hx=>?_⟩
  obtain ⟨fp,_,tn,_⟩:=p x hx
  have pos:=sq_pos_of_ne_zero tn
  rcases choices with ⟨m,_,h⟩|⟨n,_,h⟩
  · rw [(h x hx).2.2,show 2*c/3*f x*z x=(2/3*f x)*(c*z x) by ring] at pos
    exact pos_of_mul_pos_right pos (by positivity)
  · rw [(h x hx).2.2,show c*f x*z x=f x*(c*z x) by ring] at pos
    exact pos_of_mul_pos_right pos fp.le

/-- Both axes of the very same physical Gauss square have actual
one-variable profiles satisfying (D.4). The coefficients in the two
flow laws use one shared affine slope b₁. -/
theorem measured_quadratic_profiles {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (n₁ : d₁≠0) (n₂ : d₂≠0) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) :
    let a:=d₃-d₁
    let b:=d₃-d₂
    let ε:=shearOrientation (pd 2 P s)
    let η:=shearOrientation (pd 1 Q s)
    let f:=xShearRoot s (crossWeight (fun t=> -u t-v t) P 2)
    let g:=yShearRoot s (crossWeight v Q 1)
    let z:=signedShiftX s P Q
    let w:=signedShiftY s P Q a b
    let T:=fun x=>b₀+b₁*Q (leafRectangleMap s (x,0))
    let W:=fun y=>a₁-b₁*P (leafRectangleMap s (0,y))
    (∃ m n h k : ℝ,oneVariableProfile f z T m n h k (4*η*b₁) r) ∧
    (∃ m n h k : ℝ,oneVariableProfile g w W m n h k (-4*ε*b^2*b₁/a^2) r) := by
  intro a b ε η f g z w T W
  obtain ⟨⟨m,n,h,k,xrow⟩,⟨m',n',h',k',yrow⟩,_⟩:=physical_gauss_rank n₁ n₂ d12 d31 d32 square
  obtain ⟨xflow,yflow⟩:=measured_shear_flows d31 d32 square
  obtain ⟨xz,yw⟩:=signed_profile_regularity square
  refine ⟨⟨m,n,h,k,fun x hx=>?_⟩,⟨m',n',h',k',fun y hy=>?_⟩⟩
  · obtain ⟨fp,zn,tn,df,dT⟩:=xflow x hx
    exact ⟨fp,zn,tn,df,dT,xz x hx,xrow x hx⟩
  · obtain ⟨gp,wn,Wn,dg,dW⟩:=yflow y hy
    exact ⟨gp,wn,Wn,dg,dW,yw y hy,yrow y hy⟩
end
end Ericksen.OneTwist
