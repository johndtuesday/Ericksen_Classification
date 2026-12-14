import Ericksen.CylinderMeridianVisibility

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered scalar derivatives along three fields. The first letter is the outermost derivative. -/
def cartWord (D : Fin 3 → E → E) (f : E → ℝ) : List (Fin 3) → E → ℝ
  | [] => f
  | a::w => lieReading (cartWord D f w) (D a)

/-- Every finite word in analytic fields and an analytic observable is analytic. -/
theorem cart_word_analytic {D : Fin 3 → E → E} {f : E → ℝ} {x : E}
    (fields : ∀ a,AnalyticAt ℝ (D a) x) (af : AnalyticAt ℝ f x) (w : List (Fin 3)) :
    AnalyticAt ℝ (cartWord D f w) x := by
  induction w with
  | nil => exact af
  | cons a w ih => exact lieReading_analytic ih (fields a)

/-- Ordered words depend only on the germ of the observable. -/
theorem cart_word_congr (D : Fin 3 → E → E) {f g : E → ℝ} {x : E}
    (eq : f=ᶠ[𝓝 x] g) (w : List (Fin 3)) : cartWord D f w=ᶠ[𝓝 x] cartWord D g w := by
  induction w with
  | nil => exact eq
  | cons a w ih => exact ih.eventuallyEq_nhds.mono fun y h => DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) (D a y)

/-- Ordered derivatives of a fixed Cartesian scalar field in constant ruler columns. -/
def rulerWord (D : Mat) (f : V → ℝ) := cartWord (fun a _ => D a) f

/-- All finite fixed-ruler derivatives of a smooth observable remain smooth. -/
theorem ruler_word_smooth (D : Mat) {f : V → ℝ} {x : V} (af : ContDiffAt ℝ ∞ f x) (w : List (Fin 3)) :
    ContDiffAt ℝ ∞ (rulerWord D f w) x := by
  induction w with
  | nil => exact af
  | cons a w ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

/-- Along a map relating the fields by a constant scale, each derivative adds
one power of that scale. The claim is a germ, for every ordered word. -/
theorem scaled_word_transport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Fin 3 → E → E) (B : Fin 3 → F → F) (X : E → F) (r : ℝ) {x : E}
    (patch : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ X y ∧ ∀ a,fderiv ℝ X y (D a y)=r • B a (X y))
    (f : F → ℝ) (reg : ∀ w,∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (cartWord B f w) (X y))
    (w : List (Fin 3)) :
    cartWord D (f ∘ X) w =ᶠ[𝓝 x] fun y => r^w.length*cartWord B f w (X y) := by
  induction w with
  | nil => simp [cartWord,Function.comp_def]
  | cons a w ih =>
    filter_upwards [ih.eventuallyEq_nhds,patch,reg w] with y eq data af
    change fderiv ℝ (cartWord D (f ∘ X) w) y (D a y)=_
    rw [eq.fderiv_eq]
    have der := ((af.hasFDerivAt.comp y data.1.hasFDerivAt).const_mul (r^w.length)).fderiv
    change fderiv ℝ (fun y => r^w.length*(cartWord B f w ∘ X) y) y (D a y)=_
    rw [der]
    change r^w.length*fderiv ℝ (cartWord B f w) (X y) (fderiv ℝ X y (D a y))=_
    rw [data.2,map_smul,smul_eq_mul]
    simp only [List.length_cons,pow_succ,cartWord,lieReading]; ring

/-- Scalar Cartesian word read from the finite normalized state. -/
def markedWord (d : V) (G : ℝ) (w : List (Fin 3)) (i j : Fin 3) :=
  cartWord (materialRate d) (fun Y => fixedStrain d Y i j) w ∘ materialInitial G

/-- These finite-word readings extend analytically to ambient state coordinates. -/
theorem marked_word_analytic (d : V) (G : ℝ) (w : List (Fin 3)) (i j : Fin 3) (x) :
    AnalyticAt ℝ (markedWord d G w i j) x :=
  (cart_word_analytic (fun a => material_rate_analytic d a _) (((componentMap i j).analyticAt _).comp (fixed_strain_analytic ..)) w).comp
    (material_initial_analytic ..)

/-- The original smooth material Gram and every finite fixed-ruler derivative
are smooth throughout the open source. -/
theorem source_word_smooth {d : V} (f : BasedFrame d) (D : Mat) {x : V} (hx : x∈f.chart.source)
    (w : List (Fin 3)) (i j : Fin 3) : ContDiffAt ℝ ∞ (rulerWord D (fun y => sourceGram f D y i j) w) x := by
  have sm := f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)
  have col (a : Fin 3) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (placed f.chart) y (D a)) x :=
    (sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  apply ruler_word_smooth D
  change ContDiffAt ℝ ∞ (fun y => ∑ n,fderiv ℝ (placed f.chart) y (D i) n * fderiv ℝ (placed f.chart) y (D j) n) x
  exact ContDiffAt.sum fun n _ => (contDiffAt_pi.mp (col i) n).mul (contDiffAt_pi.mp (col j) n)

end
end Ericksen.Plane.CylinderModes
