import Ericksen.SignedShearFlows
import Ericksen.SeparatedProfileRank
namespace Ericksen.OneTwist
open Filter Topology Set Module Ericksen.Local Ericksen.Plane
noncomputable section

/-- A locally constant signed shift root contributes zero to its
one-variable curvature, even when the shear amplitude varies. -/
theorem constant_root_curvature {f z : ℝ → ℝ} {x c : ℝ} (eq : z =ᶠ[𝓝 x] fun _=>c) :
    shearCurvatureProfile f z x=0 := by
  have first : deriv z =ᶠ[𝓝 x] fun _=>0 :=
    (eventually_eventually_nhds.mpr eq).mono fun t h=>((hasDerivAt_const t c).congr_of_eventuallyEq h).deriv
  have second:=((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq first).deriv
  simp [shearCurvatureProfile,first.self_of_nhds,second]

/-- Evaluating (D.3) at one transverse mark excludes a constant signed
root: otherwise Gauss would force a constant shear square on the open
interval, contradicting its nonzero derivative at the origin. -/
theorem signed_root_varies {f z : ℝ → ℝ} {r s a b c d u v w : ℝ} (hr : 0<r)
    (fp : 0<f 0) (df : HasDerivAt f s 0) (moving : s≠0) (nc : c≠0) (nw : w≠0)
    (gauss : ∀ x∈Ioo (-r) r,a*shearCurvatureProfile f z x*w+b*z x*u+
      c*f x^2*w^2+d*z x^2*v=0) : ∃ x∈Ioo (-r) r,z x≠z 0 := by
  by_contra! const
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  have point (x) (hx : x∈Ioo (-r) r) : b*z 0*u+c*f x^2*w^2+d*z 0^2*v=0 := by
    have loc : z =ᶠ[𝓝 x] fun _=>z 0:=(show ∀ᶠ t in 𝓝 x,t∈Ioo (-r) r from isOpen_Ioo.mem_nhds hx).mono const
    simpa only [constant_root_curvature loc,const x hx,mul_zero,zero_mul,zero_add] using gauss x hx
  have eq : (fun x=>f x^2) =ᶠ[𝓝 0] fun _=>f 0^2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    linear_combination (norm := (field_simp [nc,nw];ring)) (point x hx-point 0 hz)/(c*w^2)
  have cut:=(df.pow 2).unique ((hasDerivAt_const 0 (f 0^2)).congr_of_eventuallyEq eq)
  exact (mul_ne_zero (mul_ne_zero two_ne_zero fp.ne') moving) (by simpa using cut)

/-- The two physical vectors of (D.3) span two-dimensional real
subspaces, and the squared shear and curvature on each side are fixed
linear combinations of the signed root and its square. -/
def quadraticShearProfiles (f z g w : ℝ → ℝ) (r : ℝ) : Prop :=
  let I:=Ioo (-r) r
  let X:=shearCurvatureProfile f z
  let Y:=shearCurvatureProfile g w
  (∃ m n u v : ℝ,∀ x∈I,f x^2=m*z x+n*z x^2 ∧ X x=u*z x+v*z x^2) ∧
  (∃ k l α β : ℝ,∀ y∈I,g y^2=k*w y+l*w y^2 ∧ Y y=α*w y+β*w y^2) ∧
  finrank ℝ (Submodule.span ℝ (Set.range (fun x : I=>![X x,z x,f x^2,z x^2])))=2 ∧
  finrank ℝ (Submodule.span ℝ (Set.range (fun y : I=>![w y,Y y,w y^2,g y^2])))=2

/-- For an active solution of the four first-order flow equations, the
unspecialized Gauss coefficients give both pairs of unequal signed-root
samples and therefore all four quadratic expressions and both ranks. -/
theorem regular_gauss_rank {f z T g w W : ℝ → ℝ} {r cx cy A B C D : ℝ}
    (hr : 0<r) (flow : shearFlowSystem f z T g w W cx cy r)
    (a : A≠0) (b : B≠0) (c : C≠0) (d : D≠0)
    (row : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,A*shearCurvatureProfile f z x*w y+B*z x*shearCurvatureProfile g w y+
      C*f x^2*w y^2+D*z x^2*g y^2=0) : quadraticShearProfiles f z g w r := by
  let I:=Ioo (-r) r
  have hz : 0∈I:=⟨neg_lt_zero.mpr hr,hr⟩
  have x0:=flow.1 0 hz
  have y0:=flow.2 0 hz
  obtain ⟨i,hi,zi⟩:=signed_root_varies hr x0.1 x0.2.2.2.1 (mul_ne_zero x0.2.1 x0.2.2.1) c y0.2.1
    (fun x hx=>row x hx 0 hz)
  obtain ⟨j,hj,wj⟩:=signed_root_varies (f:=g) (z:=w) (a:=B) (b:=A) (d:=C) (v:=f 0^2) (u:=shearCurvatureProfile f z 0)
    hr y0.1 y0.2.2.2.1 (mul_ne_zero y0.2.1 y0.2.2.1) d x0.2.1 (fun y hy=>by linear_combination row 0 hz y hy)
  let o : I:=⟨0,hz⟩
  let ix : I:=⟨i,hi⟩
  let jy : I:=⟨j,hj⟩
  obtain ⟨⟨m,n,u,v,left⟩,⟨k,l,α,β,right⟩⟩:=paired_gauss_profiles
    (X:=fun x : I=>shearCurvatureProfile f z x) (z:=fun x : I=>z x) (H:=fun x : I=>f x^2)
    (Y:=fun y : I=>shearCurvatureProfile g w y) (w:=fun y : I=>w y) (G:=fun y : I=>g y^2)
    a b c d (i:=o) (k:=ix) (j:=o) (l:=jy) x0.2.1 (flow.1 i hi).2.1 zi y0.2.1 (flow.2 j hj).2.1 wj
    (fun x y=>row x x.2 y y.2)
  refine ⟨⟨m,n,u,v,fun x hx=>left ⟨x,hx⟩⟩,⟨k,l,α,β,fun y hy=>right ⟨y,hy⟩⟩,?_,?_⟩
  · have rep (x : I) : ![shearCurvatureProfile f z x,z x,f x^2,z x^2]=shearProfileEmbedding m n u v true (z x,z x^2) := by
      rw [(left x).1,(left x).2];rfl
    rw [show (fun x : I=>![shearCurvatureProfile f z x,z x,f x^2,z x^2])=_ from funext rep]
    exact quadratic_trace_rank _ (shear_profile_embedding_injective _ _ _ _ _) (fun x : I=>z x) (i:=o) (k:=ix) x0.2.1 (flow.1 i hi).2.1 zi
  · have rep (y : I) : ![w y,shearCurvatureProfile g w y,w y^2,g y^2]=shearProfileEmbedding k l α β false (w y,w y^2) := by
      rw [(right y).1,(right y).2];rfl
    rw [show (fun y : I=>![w y,shearCurvatureProfile g w y,w y^2,g y^2])=_ from funext rep]
    exact quadratic_trace_rank _ (shear_profile_embedding_injective _ _ _ _ _) (fun y : I=>w y) (i:=o) (k:=jy) y0.2.1 (flow.2 j hj).2.1 wj

/-- Both exact span dimensions and the four quadratic profiles hold on
the fixed-label square constructed from the actual pair of developments. -/
theorem physical_gauss_rank {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (n₁ : d₁≠0) (n₂ : d₂≠0) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) :
    quadraticShearProfiles (xShearRoot s (crossWeight (fun t=> -u t-v t) P 2)) (signedShiftX s P Q)
      (yShearRoot s (crossWeight v Q 1)) (signedShiftY s P Q (d₃-d₁) (d₃-d₂)) r := by
  let a:=d₃-d₁
  let b:=d₃-d₂
  let ε:=shearOrientation (pd 2 P s)
  let η:=shearOrientation (pd 1 Q s)
  have en : ε≠0:=by dsimp [ε,shearOrientation];split <;> norm_num
  have nn : η≠0:=by dsimp [η,shearOrientation];split <;> norm_num
  have an : a≠0:=sub_ne_zero.mpr d31
  have bn : b≠0:=sub_ne_zero.mpr d32
  apply regular_gauss_rank square.radius (measured_shear_flows d31 d32 square)
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero bn) nn) n₁)
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero bn) en) n₂)
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr d12) (pow_ne_zero 2 bn)) (mul_ne_zero n₂ (pow_ne_zero 2 an)))
    (neg_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr d12) n₁))
  intro x hx y hy
  have eq:=(square.onSquare x hx y hy).2.2.2.2.2.2.2.2
  simpa only [separatedGaussAt,sub_eq_add_neg,neg_mul] using eq
end
end Ericksen.OneTwist
