import Ericksen.Cartesian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- The positive real square root on either signed radicand interval of F.3.11. -/
def properLeafRoot (d s x : ℝ) := Real.sqrt (s*(x^2+d))

/-- The real parameter v = x/r. Its two complex boundary values satisfy v² = s. -/
def properLeafSlope (d s x : ℝ) := x/properLeafRoot d s x

/-- Both actual one-variable derivatives, including the orientation sign
on a negative-radicand interval. -/
theorem proper_root_slope_jets {d s x : ℝ} (pos : 0<s*(x^2+d)) :
    let r:=properLeafRoot d s x
    HasDerivAt (properLeafRoot d s) (s*x/r) x ∧ HasDerivAt (properLeafSlope d s) (s*d/r^3) x := by
  intro r
  have rr : r^2=s*(x^2+d) := Real.sq_sqrt pos.le
  have rn : r≠0 := (Real.sqrt_pos.mpr pos).ne'
  have inside:=(((hasDerivAt_id x).pow 2).add_const d).const_mul s
  have root : HasDerivAt (properLeafRoot d s) (s*x/r) x := by
    convert inside.sqrt pos.ne' using 1
    dsimp [r,properLeafRoot]
    ring
  refine ⟨root,?_⟩
  convert (hasDerivAt_id x).div root rn using 1
  change s*d/r^3=(1*r-x*(s*x/r))/r^2
  field_simp [rn]
  linear_combination -r^3*rr

/-- Away from the two exceptional slopes, v has infinite image on every
nonempty open interval of fixed radicand sign. -/
theorem proper_slope_infinite {a z d s : ℝ} (width : a<z) (sd : s*d≠0)
    (pos : ∀ x∈Ioo a z,0<s*(x^2+d)) : ((properLeafSlope d s) '' Ioo a z).Infinite := by
  have jets (x) (hx : x∈Ioo a z) := (proper_root_slope_jets (pos x hx)).2
  have cont : ContinuousOn (properLeafSlope d s) (Ioo a z) :=
    fun x hx=>(jets x hx).continuousAt.continuousWithinAt
  apply (Ioo_infinite width).image
  rcases lt_or_gt_of_ne sd with neg|positive
  · apply StrictAntiOn.injOn
    apply strictAntiOn_of_deriv_neg (convex_Ioo a z) cont
    intro x hx
    have hx':=interior_subset hx
    rw [(jets x hx').deriv]
    exact div_neg_of_neg_of_pos neg (pow_pos (Real.sqrt_pos.mpr (pos x hx')) _)
  · apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioo a z) cont
    intro x hx
    have hx':=interior_subset hx
    rw [(jets x hx').deriv]
    exact div_pos positive (pow_pos (Real.sqrt_pos.mpr (pos x hx')) _)

/-- Solve the printed scalar balance (x²+d)g′ − xg = k for g = φ′
on any fixed-sign open interval. The slope reading F = g′ and primitive
g use the same two constants for both signs of the radicand. -/
theorem proper_leaf_balance_solution {a z d s k : ℝ} {g F : ℝ → ℝ}
    (hd : d≠0) (ss : s^2=1) (pos : ∀ x∈Ioo a z,0<s*(x^2+d))
    (reg : ∀ x∈Ioo a z,HasDerivAt g (F x) x)
    (balance : ∀ x∈Ioo a z,(x^2+d)*F x-x*g x=k) :
    ∃ A B : ℝ,∀ x∈Ioo a z,g x=A*x+s*B*properLeafRoot d s x ∧ F x=A+B*properLeafSlope d s x := by
  let A:=k/d
  let r:=properLeafRoot d s
  let h:=fun x=>(g x-A*x)/r x
  have ka : k=A*d := by dsimp [A];field_simp
  have hz (x) (hx : x∈Ioo a z) : HasDerivAt h 0 x := by
    have rn : r x≠0 := (Real.sqrt_pos.mpr (pos x hx)).ne'
    have rr : (r x)^2=s*(x^2+d) := Real.sq_sqrt (pos x hx).le
    have der:=((reg x hx).sub ((hasDerivAt_id x).const_mul A)).div (proper_root_slope_jets (pos x hx)).1 rn
    convert der using 1
    change 0=((F x-A*1)*r x-(g x-A*x)*(s*x/r x))/(r x)^2
    field_simp [rn]
    linear_combination -(F x-A)*rr-s*(balance x hx) - s*ka
  obtain ⟨C,const⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx=>(hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(hz x hx).deriv)
  refine ⟨A,s*C,?_⟩
  intro x hx
  have rn : r x≠0 := (Real.sqrt_pos.mpr (pos x hx)).ne'
  have eq : g x-A*x=C*r x := (div_eq_iff rn).mp (const x hx)
  have gform : ∀ᶠ t in 𝓝 x,g t=A*t+C*r t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have rt : r t≠0 := (Real.sqrt_pos.mpr (pos t ht)).ne'
    linarith only [(div_eq_iff rt).mp (const t ht)]
  have slope:=((hasDerivAt_id x).const_mul A).add ((proper_root_slope_jets (pos x hx)).1.const_mul C)
  have matchSlope:=(reg x hx).unique (slope.congr_of_eventuallyEq gform)
  constructor
  · change g x=A*x+s*(s*C)*r x
    linear_combination eq-C*r x*ss
  · change F x=A+s*C*(x/r x)
    change F x=A*1+C*(s*x/r x) at matchSlope
    linear_combination matchSlope
end
end Ericksen.OneTwist
