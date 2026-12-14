import AppendixJ.CylinderLine
import AppendixJ.ScaleChart

set_option maxHeartbeats 2000000

namespace Ericksen.AppendixJ

variable {R : Type*} [CommRing R]

/-- Bracket coordinates in the order (01,02,12). The two parameters are the
components of the only potentially nonzero bracket in the nonaxial plane. -/
def cylinderBrackets (m : Fin 3) (a b : R) : Fin 9 → R :=
  ![![0,0,0,0,0,0,0,a,b], ![0,0,0,a,0,b,0,0,0], ![a,b,0,0,0,0,0,0,0]] m

/-- Scale rates in the same labeled frame. The axial rate is zero. -/
def cylinderRates (m : Fin 3) (a b : R) : Fin 3 → R :=
  ![![0,b,-a], ![b,0,-a], ![b,-a,0]] m

/-- The six selected first derivatives on a cylinder. -/
def cylinderFirst (m : Fin 3) (a b : R) : Fin 6 → R :=
  ![![0,0,0,0,0,-a*b], ![0,0,0,-a*b,0,0], ![-a*b,0,0,0,0,0]] m

/-- The seventeen polynomial readings include the two selected higher derivatives. -/
def cylinderState (m : Fin 3) (a b : R) : Fin 17 → R :=
  Fin.append (Fin.append (cylinderBrackets m a b) (cylinderFirst m a b)) (fun _ : Fin 2 => 0)

/-- The two active bracket slots recover the parameters, including at the unmixed points. -/
theorem cylinder_parameters (m : Fin 3) (a b : R) :
    cylinderState m a b (![7,3,0] m) = a ∧ cylinderState m a b (![8,5,1] m) = b := by
  fin_cases m <;> exact ⟨rfl,rfl⟩

theorem cylinder_parameters_injective (m : Fin 3) :
    Function.Injective (fun x : R × R => cylinderState m x.1 x.2) := by
  intro p q eq
  obtain ⟨ap,bp⟩ := cylinder_parameters m p.1 p.2
  obtain ⟨aq,bq⟩ := cylinder_parameters m q.1 q.2
  exact Prod.ext ((ap.symm.trans (congrFun eq _)).trans aq) ((bp.symm.trans (congrFun eq _)).trans bq)

/-- Polynomial parametrization commutes with every change of coefficients. -/
theorem cylinderState_map {T : Type*} [CommRing T] (f : R →+* T) (m : Fin 3) (a b : R) (i : Fin 17) :
    f (cylinderState m a b i) = cylinderState m (f a) (f b) i := by
  fin_cases m <;> fin_cases i <;> first | rfl | exact map_zero f | exact (map_mul f _ _).trans (congrArg (· * f b) (map_neg f a))

/-- The three cylinder cones meet only at the vertex. -/
theorem cylinder_axes_separate (m n : Fin 3) (different : m ≠ n) (a b c d : R)
    (same : cylinderState m a b = cylinderState n c d) : a = 0 ∧ b = 0 := by
  obtain ⟨ha,hb⟩ := cylinder_parameters m a b
  rw [same] at ha hb
  fin_cases m <;> fin_cases n <;> first | exact False.elim (different rfl) | exact ⟨ha.symm,hb.symm⟩

def cylinderWeight : Fin 17 → ℕ :=
  Fin.append (Fin.append (fun _ : Fin 9 => 1) (fun _ : Fin 6 => 2)) (fun _ : Fin 2 => 3)

/-- The coordinate charts describe weighted scaling on all three cylinder lines. -/
theorem cylinderState_scale (m : Fin 3) (a b t : R) (i : Fin 17) :
    cylinderState m (t*a) (t*b) i = t ^ cylinderWeight i * cylinderState m a b i := by
  fin_cases m <;> fin_cases i <;>
    first
    | change t*a = t^1*a; ring
    | change t*b = t^1*b; ring
    | change -(t*a)*(t*b) = t^2*(-a*b); ring
    | change 0 = _ * (0 : R); exact (mul_zero _).symm

/-- The finite chart of the third-axis cylinder agrees with the local contact calculations. -/
theorem cylinderState_third_chart (a : ℂ) : cylinderState 2 a 1 = cylinderPoint a := by
  funext i
  fin_cases i <;> simp [cylinderPoint,cylinderPolynomials] <;>
    first | rfl | change -a*1 = -a; ring

/-- Every nonvertex ray has a representative in the finite chart or the single
unmixed point at infinity. Both endpoints occur for each choice of axis. -/
theorem cylinder_chart_cover (m : Fin 3) (a b : ℂ) (nonvertex : a ≠ 0 ∨ b ≠ 0) :
    (∃ t : ℂˣ, ∃ u : ℂ, cylinderState m a b = scale cylinderWeight t (cylinderState m u 1)) ∨
    (∃ t : ℂˣ, cylinderState m a b = scale cylinderWeight t (cylinderState m 1 0)) := by
  by_cases hb : b = 0
  · subst b
    refine Or.inr ⟨Units.mk0 a (nonvertex.resolve_right (by simp)),?_⟩
    funext i
    simpa [scale] using cylinderState_scale m 1 0 a i
  · refine Or.inl ⟨Units.mk0 b hb,a/b,?_⟩
    funext i
    change cylinderState m a b i = b ^ cylinderWeight i * cylinderState m (a/b) 1 i
    rw [← cylinderState_scale,show b * (a/b) = a by field_simp,mul_one]

end Ericksen.AppendixJ
