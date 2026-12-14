import Ericksen.ShearRootRulers
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The separated bilinear equation (D.3), with all four manuscript
coefficients and with the actual one-variable curvature operators. -/
def separatedGaussAt (f z g w : ℝ → ℝ) (d₁ d₂ d₃ ε η x y : ℝ) : Prop :=
  let a:=d₃-d₁
  let b:=d₃-d₂
  2*b*η/d₁*shearCurvatureProfile f z x*w y+2*b*ε/d₂*z x*shearCurvatureProfile g w y+
    (d₁-d₂)*b^2/(d₂*a^2)*(f x)^2*(w y)^2-(d₁-d₂)/d₁*(z x)^2*(g y)^2=0

/-- After the two curvature jets have been read, the four coefficients
follow from the paired Gauss row. No ordering of the simple weights is
assumed, and both shear orientations may be negative. -/
theorem separated_gauss_coefficients {d₁ d₂ d₃ ε η α β X Y H K p q : ℝ}
    (n₁ : d₁≠0) (n₂ : d₂≠0) (da : d₃≠d₁) (db : d₃≠d₂)
    (e : ε^2=1) (n : η^2=1) (pn : p≠0) (qn : q≠0)
    (jx : X=H/(p*Real.exp (2*α))) (jy : Y=K/(q*Real.exp (2*β)))
    (law : (d₃/d₁-1)*(H/Real.exp α^2)+(d₃/d₂-1)*(K/Real.exp β^2)=
      -(d₁-d₂)/4*((p*Real.exp (2*α))^2*p^2/d₂-(q*Real.exp (2*β))^2*q^2/d₁)) :
    let a:=d₃-d₁
    let b:=d₃-d₂
    let w:=η*a/(2*b)*p
    let z:=ε/2*q
    2*b*η/d₁*X*w+2*b*ε/d₂*z*Y+
      (d₁-d₂)*b^2/(d₂*a^2)*(p*Real.exp (2*α))^2*w^2-(d₁-d₂)/d₁*z^2*(q*Real.exp (2*β))^2=0 := by
  intro a b w z
  have an : a≠0:=sub_ne_zero.mpr da
  have bn : b≠0:=sub_ne_zero.mpr db
  have ex (t : ℝ) : Real.exp (2*t)=Real.exp t^2:=by rw [two_mul,Real.exp_add,pow_two]
  rw [jx,jy]
  have ax : 2*b*η/d₁*(H/(p*Real.exp (2*α)))*w=(d₃/d₁-1)*(H/Real.exp α^2) := by
    dsimp only [w];rw [ex];field_simp [n₁,bn,pn,Real.exp_ne_zero];dsimp only [a]
    ring_nf;rw [n];ring
  have ay : 2*b*ε/d₂*z*(K/(q*Real.exp (2*β)))=(d₃/d₂-1)*(K/Real.exp β^2) := by
    dsimp only [z];rw [ex];field_simp [n₂,qn,Real.exp_ne_zero];dsimp only [b]
    ring_nf;rw [e];ring
  rw [ax,ay,law]
  dsimp only [w,z]
  simp only [mul_pow,div_pow,n,e,one_mul,one_div]
  field_simp [an,bn,n₁,n₂];ring

/-- On a square with the measured Codazzi traces, all four physical
roots satisfy (D.3). No affine integration constants enter the proof. -/
theorem measured_separated_gauss {a b P Q : V → ℝ} {s : V} {r d₁ d₂ d₃ ε η : ℝ}
    (hr : 0<r) (n₁ : d₁≠0) (n₂ : d₂≠0) (da : d₃≠d₁) (db : d₃≠d₂)
    (es : ε^2=1) (ns : η^2=1)
    (data : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,ShearSquareData a b P Q d₁ d₂ d₃ ε η (leafRectangleMap s (x,y)))
    (active : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,pd 2 P (leafRectangleMap s (x,y))≠0 ∧ pd 1 Q (leafRectangleMap s (x,y))≠0) :
    let μ:=fun x y=>leafRectangleMap s (x,y)
    let f:=fun x=>shearRoot (crossWeight a P 2 (μ x 0))
    let g:=fun y=>shearRoot (crossWeight b Q 1 (μ 0 y))
    let z:=fun x=>ε/2*shearRoot (pd 1 Q (μ x 0))
    let w:=fun y=>η*(d₃-d₁)/(2*(d₃-d₂))*shearRoot (pd 2 P (μ 0 y))
    ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,separatedGaussAt f z g w d₁ d₂ d₃ ε η x y := by
  intro μ f g z w
  let p:=fun y=>shearRoot (pd 2 P (μ 0 y))
  let q:=fun x=>shearRoot (pd 1 Q (μ x 0))
  let scaleY:=η*(d₃-d₁)/(2*(d₃-d₂))
  let scaleX:=ε/2
  have tr:=square_shear_traces hr data
  have roots (x) (hx : x∈Ioo (-r) r) (y) (hy : y∈Ioo (-r) r) :
      (f x=p y*Real.exp (2*a (μ x y)) ∧ p y=f x*Real.exp (-2*a (μ x y)) ∧
      crossWeight a P 2 (μ x y)*pd 2 P (μ x y)=f x^2*p y^2) ∧
      (g y=q x*Real.exp (2*b (μ x y)) ∧ q x=g y*Real.exp (-2*b (μ x y)) ∧
      crossWeight b Q 1 (μ x y)*pd 1 Q (μ x y)=g y^2*q x^2) := by
    obtain ⟨tf,tg,tq,tp⟩:=tr x hx y hy
    dsimp only [f,g,p,q];rw [←tf,←tg,←tp,←tq]
    exact ⟨shear_root_ruler _ _,shear_root_ruler _ _⟩
  intro x hx y hy
  have ix : ∀ᶠ t in 𝓝 x,t∈Ioo (-r) r:=isOpen_Ioo.mem_nhds hx
  have iy : ∀ᶠ t in 𝓝 y,t∈Ioo (-r) r:=isOpen_Ioo.mem_nhds hy
  obtain ⟨tf,tg,tq,tp⟩:=tr x hx y hy
  obtain ⟨px,qy⟩:=active x hx y hy
  have pn : p y≠0:=(signed_shear_root (tp ▸ px)).1.ne'
  have qn : q x≠0:=(signed_shear_root (tq ▸ qy)).1.ne'
  obtain ⟨rf,rg⟩:=roots x hx y hy
  have fn : f x≠0:=rf.1 ▸ mul_ne_zero pn (Real.exp_ne_zero _)
  have gn : g y≠0:=rg.1 ▸ mul_ne_zero qn (Real.exp_ne_zero _)
  have en : ε≠0:=by intro h;simp [h] at es
  have nn : η≠0:=by intro h;simp [h] at ns
  have zn : z x≠0:=mul_ne_zero (div_ne_zero en two_ne_zero) qn
  have wn : w y≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero nn (sub_ne_zero.mpr da))
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr db))) pn
  have jets:=rectangle_curvature_jets (a:=a) (b:=b) (s:=s)
    (ix.mono fun t ht=>(data t ht y hy).secondLog) (iy.mono fun t ht=>(data x hx t ht).firstLog)
    fn zn gn wn (ix.mono fun t ht=>(roots t ht y hy).1.1)
    (tx:=scaleX*g y) (ix.mono fun t ht=>by change scaleX*q t=_;rw [(roots t ht y hy).2.2.1];ring)
    (iy.mono fun t ht=>(roots x hx t ht).2.1)
    (ty:=scaleY*f x) (iy.mono fun t ht=>by change scaleY*p t=_;rw [(roots x hx t ht).1.2.1];ring)
  have row:=(data x hx y hy).rows.2.2.2
  rw [rf.2.2,rg.2.2,rf.1,rg.1] at row
  unfold separatedGaussAt
  rw [rf.1,rg.1]
  exact separated_gauss_coefficients n₁ n₂ da db es ns pn qn (rf.1 ▸ jets.1) (rg.1 ▸ jets.2) row
end
end Ericksen.OneTwist
