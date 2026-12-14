import Ericksen.PhysicalShearAffines
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The scalar curvature profile in (D.3), for a shear root h and a
signed shift root k along one leaf coordinate. -/
def shearCurvatureProfile (h k : ℝ → ℝ) (t : ℝ) :=
  (deriv (deriv k) t/(2*k t)-3/4*(deriv k t/k t)^2-deriv h t*deriv k t/(4*h t*k t))/h t

/-- Two exponential ruler profiles give the exact first and second
derivatives in the one-variable curvature formula. The multiplicative
constants may have either sign; only the two measured values must be nonzero. -/
theorem exponential_curvature_jet {h k a b db : ℝ → ℝ} {s t x av bv bb : ℝ}
    (hf : h =ᶠ[𝓝 x] fun u=>s*Real.exp (2*a u))
    (kf : k =ᶠ[𝓝 x] fun u=>t*Real.exp (-2*b u))
    (da : HasDerivAt a av x) (d : ∀ᶠ u in 𝓝 x,HasDerivAt b (db u) u)
    (bval : db x=bv) (d2 : HasDerivAt db bb x) (hn : h x≠0) (kn : k x≠0) :
    shearCurvatureProfile h k x= -(bb+(bv-av)*bv)/h x := by
  have h':=(((da.const_mul 2).exp.const_mul s).congr_of_eventuallyEq hf).deriv
  have first : ∀ᶠ u in 𝓝 x,HasDerivAt k (k u*(-2*db u)) u := by
    filter_upwards [d,eventually_eventually_nhds.mpr kf] with u e eq
    have v:=(((e.const_mul (-2)).exp.const_mul t).congr_of_eventuallyEq eq)
    convert v using 1;rw [eq.self_of_nhds];ring
  have k':=first.self_of_nhds
  have k'' := ((k'.mul (d2.const_mul (-2))).congr_of_eventuallyEq (first.mono fun _ e=>e.deriv)).deriv
  change deriv h x=s*(Real.exp (2*a x)*(2*av)) at h'
  have hder : deriv h x=h x*(2*av):=by rw [h',hf.self_of_nhds];ring
  unfold shearCurvatureProfile
  rw [k'',k'.deriv,hder,bval]
  field_simp [hn,kn];ring

/-- The two coordinate-line curvature calculations on a leaf square.
The measured ruler derivatives are evaluated at the actual physical
point. Only identities near the selected line parameter are needed. -/
theorem rectangle_curvature_jets {a b : V → ℝ} {s : V} {x y : ℝ} {f z g w : ℝ → ℝ}
    {sx tx sy ty : ℝ}
    (reg : ∀ᶠ t in 𝓝 x,ContDiffAt ℝ ∞ b (leafRectangleMap s (t,y)))
    (reg' : ∀ᶠ t in 𝓝 y,ContDiffAt ℝ ∞ a (leafRectangleMap s (x,t)))
    (fn : f x≠0) (zn : z x≠0) (gn : g y≠0) (wn : w y≠0)
    (fx : f =ᶠ[𝓝 x] fun t=>sx*Real.exp (2*a (leafRectangleMap s (t,y))))
    (zx : z =ᶠ[𝓝 x] fun t=>tx*Real.exp (-2*b (leafRectangleMap s (t,y))))
    (gy : g =ᶠ[𝓝 y] fun t=>sy*Real.exp (2*b (leafRectangleMap s (x,t))))
    (wy : w =ᶠ[𝓝 y] fun t=>ty*Real.exp (-2*a (leafRectangleMap s (x,t)))) :
    let m:=leafRectangleMap s (x,y)
    shearCurvatureProfile f z x= -(pd 1 (pd 1 b) m+(pd 1 b m-pd 1 a m)*pd 1 b m)/f x ∧
    shearCurvatureProfile g w y= -(pd 2 (pd 2 a) m+(pd 2 a m-pd 2 b m)*pd 2 a m)/g y := by
  have ar:=reg'.self_of_nhds
  have br:=reg.self_of_nhds
  exact ⟨exponential_curvature_jet fx zx (rectangle_reading_derivatives (ar.differentiableAt (by decide))).1
    (reg.mono fun _ e=>(rectangle_reading_derivatives (e.differentiableAt (by decide))).1) rfl
    (rectangle_reading_derivatives ((pd_smooth br 1).differentiableAt (by decide))).1 fn zn,
    exponential_curvature_jet gy wy (rectangle_reading_derivatives (br.differentiableAt (by decide))).2
    (reg'.mono fun _ e=>(rectangle_reading_derivatives (e.differentiableAt (by decide))).2) rfl
    (rectangle_reading_derivatives ((pd_smooth ar 2).differentiableAt (by decide))).2 gn wn⟩
end
end Ericksen.OneTwist
