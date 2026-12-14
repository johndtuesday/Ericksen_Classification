import Ericksen.TransverseChartGerms

namespace Ericksen.OneTwist
open Filter Set Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A constant measurement in the restricted chart. -/
def chartConstant {z : V} (U : Set V) (k : ℝ) : chartGermRing z U :=
  chartReading U (fun _ => k) contDiffAt_const

/-- Exponentiation on the actual restricted smooth scalar germs. -/
def chartExp {z : V} {U : Set V} (a : chartGermRing z U) : chartGermRing z U :=
  ⟨Germ.map Real.exp a.val,by
    obtain ⟨f,h,e⟩:=a.property
    exact ⟨_,h.exp,by rw [←e];rfl⟩⟩

/-- Positive exponentials cancel regardless of the shape of the open locus. -/
theorem chart_exp_regular {z : V} {U : Set V} (a : chartGermRing z U) : IsLeftRegular (chartExp a) := by
  obtain ⟨f,h,e⟩:=a.property
  have ha : chartReading U f h=a := Subtype.ext e
  rw [←ha];exact chart_reading_regular (f:=fun x => Real.exp (f x)) (h:=h.exp) (.of_forall fun _ => Real.exp_ne_zero _)

/-- Multiplication of exponentials in the restricted chart adds their logarithms. -/
theorem chart_exp_add {z : V} {U : Set V} (a b : chartGermRing z U) :
    chartExp (a+b)=chartExp a*chartExp b := by
  obtain ⟨f,h,e⟩:=a.property;obtain ⟨g,k,eg⟩:=b.property
  rw [←(show chartReading U f h=a from Subtype.ext e),←(show chartReading U g k=b from Subtype.ext eg)]
  apply Subtype.ext;apply Germ.coe_eq.mpr
  exact .of_forall fun x => Real.exp_add (f x) (g x)

/-- The exponential of the opposite logarithm supplies the required inverse. -/
theorem chart_exp_unit {z : V} {U : Set V} (a : chartGermRing z U) : chartExp a*chartExp (-a)=1 := by
  rw [←chart_exp_add,add_neg_cancel]
  apply Subtype.ext;apply Germ.coe_eq.mpr;exact .of_forall fun _ => Real.exp_zero

/-- Coordinate derivatives annihilate constant scalars on the restricted locus. -/
theorem chart_constant_rate {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3) (k : ℝ) :
    chartDerivative (z:=z) op i (chartConstant U k)=0 := by
  apply Subtype.ext;apply Germ.coe_eq.mpr
  exact .of_forall fun x => by change pd i (fun _ => k) x=0; simp [pd]

/-- The exponential chain rule holds for restricted smooth germs and all
three physical coordinate directions. -/
theorem chart_exp_rate {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3) (a : chartGermRing z U) :
    chartDerivative op i (chartExp a)=chartExp a*chartDerivative op i a := by
  obtain ⟨f,h,e⟩:=a.property;rw [←(show chartReading U f h=a from Subtype.ext e)]
  apply Subtype.ext;apply Germ.coe_eq.mpr;apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞)≤∞)).eventually (by norm_num)] with x hx
  change fderiv ℝ (fun y => Real.exp (f y)) x _ = Real.exp (f x)*pd i f x
  rw [((hx.differentiableAt le_rfl).hasFDerivAt.exp).fderiv];simp [pd]

/-- Every positive natural numeral cancels in the restricted real chart ring. -/
theorem chart_natural_regular {z : V} {U : Set V} (n : ℕ) (hn : n≠0) :
    IsLeftRegular (n:chartGermRing z U) := by
  exact chart_reading_regular (f:=fun _ => (n:ℝ)) (h:=contDiffAt_const)
    (.of_forall fun _ => Nat.cast_ne_zero.mpr hn)

end
end Ericksen.OneTwist
