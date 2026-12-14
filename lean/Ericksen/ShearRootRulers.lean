import Ericksen.SeparatedCurvatureJet
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Positive magnitude used for each shear and shift root on a regular square. -/
def shearRoot (p : ℝ) := Real.sqrt |p|

/-- Orientation of a nonzero shift derivative on the selected square. -/
def shearOrientation (p : ℝ) : ℝ := if 0<p then 1 else -1

/-- The root square, strict positivity, and signed reconstruction of the shift. -/
theorem signed_shear_root {p : ℝ} (nz : p≠0) :
    0<shearRoot p ∧ shearRoot p^2=|p| ∧ shearOrientation p^2=1 ∧
    p=shearOrientation p*shearRoot p^2 := by
  have sq : shearRoot p^2=|p|:=Real.sq_sqrt (abs_nonneg _)
  refine ⟨Real.sqrt_pos.mpr (abs_pos.mpr nz),sq,?_,?_⟩
  · unfold shearOrientation;split <;> norm_num
  · rw [sq];rcases lt_or_gt_of_ne nz with h|h
    · simp [shearOrientation,not_lt.mpr h.le,abs_of_neg h]
    · simp [shearOrientation,h,abs_of_pos h]

/-- A continuous nonvanishing germ keeps its sign after restriction. -/
theorem shear_orientation_germ {f : V → ℝ} {x : V} (ct : ContinuousAt f x) (nz : f x≠0) :
    ∀ᶠ y in 𝓝 x,shearOrientation (f y)=shearOrientation (f x) := by
  rcases lt_or_gt_of_ne nz with h|h
  · filter_upwards [ct.eventually_lt continuousAt_const h] with y hy
    simp [shearOrientation,not_lt.mpr hy.le,not_lt.mpr h.le]
  · filter_upwards [continuousAt_const.eventually_lt ct h] with y hy
    simp [shearOrientation,h,hy]

/-- Codazzi in either label gives a root equal to the shift root times
the squared physical length, as well as its inverse expression and the
physical product of weight and shift derivative. -/
theorem shear_root_ruler (a p : ℝ) :
    shearRoot (Real.exp a^4*p)=shearRoot p*Real.exp (2*a) ∧
    shearRoot p=shearRoot (Real.exp a^4*p)*Real.exp (-2*a) ∧
    (Real.exp a^4*p)*p=shearRoot (Real.exp a^4*p)^2*shearRoot p^2 := by
  have first : shearRoot (Real.exp a^4*p)=shearRoot p*Real.exp (2*a) := by
    have e:=cross_weight_root (A:=Real.exp a) p 1
    simp only [mul_one] at e
    unfold shearRoot;rw [e,two_mul,Real.exp_add];ring
  refine ⟨first,?_,?_⟩
  · rw [first,mul_assoc,←Real.exp_add];ring_nf;simp
  · unfold shearRoot;rw [Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (abs_nonneg _),abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp a^4),mul_assoc,mul_assoc,abs_mul_abs_self]

/-- Regularity, ordered chart equations, and two measured shift signs at
one point. Orientations are held fixed when taking a whole square. -/
structure ShearSquareData (a b P Q : V → ℝ) (d₁ d₂ d₃ ε η : ℝ) (m : V) : Prop where
  firstLog : ContDiffAt ℝ ∞ a m
  secondLog : ContDiffAt ℝ ∞ b m
  firstAxis : transportAxisAt 1 2 (crossWeight a P 2) Q m
  secondAxis : transportAxisAt 2 1 (crossWeight b Q 1) P m
  rows : directionalShearLaws 1 2 a b P Q d₁ d₂ d₃ m
  firstSign : shearOrientation (pd 2 P m)=ε
  secondSign : shearOrientation (pd 1 Q m)=η

/-- The four measured magnitudes on the square equal their one-variable
axis traces. The squared ruler lengths and shear products can therefore
be read using only the four actual axis profiles. -/
theorem square_shear_traces {a b P Q : V → ℝ} {s : V} {r d₁ d₂ d₃ ε η : ℝ} (hr : 0<r)
    (data : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,ShearSquareData a b P Q d₁ d₂ d₃ ε η (leafRectangleMap s (x,y))) :
    let F:=crossWeight a P 2
    let G:=crossWeight b Q 1
    let μ:=fun x y=>leafRectangleMap s (x,y)
    ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      F (μ x y)=F (μ x 0) ∧ G (μ x y)=G (μ 0 y) ∧
      pd 1 Q (μ x y)=pd 1 Q (μ x 0) ∧ pd 2 P (μ x y)=pd 2 P (μ 0 y) := by
  intro F G μ
  have fst:=fun x hx y hy=>(data x hx y hy).firstAxis
  have snd:=fun x hx y hy=>(data x hx y hy).secondAxis
  have trF:=(rectangle_reading_traces hr (fun x hx y hy=>(fst x hx y hy).1.differentiableAt (by decide))).1
    (fun x hx y hy=>(fst x hx y hy).2.2.2.1)
  have trG:=(rectangle_reading_traces hr (fun x hx y hy=>(snd x hx y hy).1.differentiableAt (by decide))).2
    (fun x hx y hy=>(snd x hx y hy).2.2.2.1)
  have trQ:=(rectangle_reading_traces hr (fun x hx y hy=>(pd_smooth (fst x hx y hy).2.1 1).differentiableAt (by decide))).1
    (fun x hx y hy=>(fst x hx y hy).2.2.2.2.1)
  have trP:=(rectangle_reading_traces hr (fun x hx y hy=>(pd_smooth (snd x hx y hy).2.1 2).differentiableAt (by decide))).2
    (fun x hx y hy=>(snd x hx y hy).2.2.2.2.1)
  exact fun x hx y hy=>⟨trF x hx y hy,trG x hx y hy,trQ x hx y hy,trP x hx y hy⟩
end
end Ericksen.OneTwist
