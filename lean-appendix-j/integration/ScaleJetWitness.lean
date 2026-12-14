import Ericksen.AmbientCompatibilityCone

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Compatibility MvPolynomial
open scoped ContDiff

/-- A polynomial test field on three real variables. Only its action on the
scale coordinate matters. The compatibility lemma requires the bracket
identity and smoothness, and permits dependent test fields. -/
def scaleTestField (k : Vec 3) (i : Fin 3) (y : V) : V := fun _ => k i * (y 0)^2

def scaleTestBrackets (B : Vec 9) (y : V) : Vec 9 := y 0 • B

/-- Derivative of a linear scale reading in one test direction. -/
theorem scale_test_linear (k : Vec 3) (i : Fin 3) (c : ℝ) (y : V) :
    along (scaleTestField k i) (fun z => z 0*c) y = k i*(y 0)^2*c := by
  unfold along
  rw [((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) y).mul_const c).fderiv]
  simp [scaleTestField,mul_comm]

/-- Derivative of a selected quadratic reading supplies the cubic jet. -/
theorem scale_test_quadratic (k : Vec 3) (i : Fin 3) (c : ℝ) (y : V) :
    along (scaleTestField k i) (fun z => c*(z 0)^2) y = 2*k i*c*(y 0)^3 := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) y
  unfold along
  simp only [pow_two]
  rw [((h.mul h).const_mul c).fderiv]
  simp [scaleTestField]
  ring

theorem scale_test_jet (k : Vec 3) (B : Vec 9) (y : V) (s : Fin 27) :
    jet (scaleTestField k) (scaleTestBrackets B) y s =
      k (unpack (m := 3) (n := 9) s).1 * (y 0)^2 * B (unpack (m := 3) (n := 9) s).2 :=
  scale_test_linear k _ _ y

/-- Mixed derivatives of the auxiliary fields commute. -/
theorem scale_test_commutes (k : Vec 3) (i j : Fin 3) (y : V) :
    bracket (scaleTestField k i) (scaleTestField k j) y = 0 := by
  have der (r s : Fin 3) (u : Fin 3) :
      fderiv ℝ (scaleTestField k r) y (scaleTestField k s y) u =
        along (scaleTestField k s) (fun z => k r * (z 0)^2) y := by
    have H : DifferentiableAt ℝ (scaleTestField k r) y := by unfold scaleTestField; fun_prop
    exact (DFunLike.congr_fun ((hasFDerivAt_pi'.mp H.hasFDerivAt u).fderiv) _).symm
  funext u
  change fderiv ℝ (scaleTestField k j) y (scaleTestField k i y) u -
    fderiv ℝ (scaleTestField k i) y (scaleTestField k j y) u = 0
  rw [der,der,scale_test_quadratic,scale_test_quadratic]
  ring

/-- Contracting each structure bracket with the rates gives the exact
bracket identity required by the original frame evolution theorem. -/
theorem scale_test_bracket_identity (k : Vec 3) (B : Vec 9)
    (ann : ∀ p : Fin 3, ∑ j, B (idx p j)*k j = 0) (y : V) (p : Fin 3) :
    bracket (scaleTestField k (lo p)) (scaleTestField k (hi p)) y =
      ∑ j, scaleTestBrackets B y (idx p j) • scaleTestField k j y := by
  rw [scale_test_commutes]
  funext u
  simp only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,scaleTestBrackets,scaleTestField,smul_eq_mul]
  calc 0 = (y 0)^3 * ∑ j, B (idx p j)*k j := by rw [ann, mul_zero]
       _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

/-- A polynomial scale jet satisfying the finite initial equations gives a
point of the original radical, infinitely prolonged ideal. -/
theorem scale_test_in_paper_cone (d : V) (spec : Spectrum d) (k : Vec 3) (B : Vec 9)
    (ann : ∀ p : Fin 3, ∑ j, B (idx p j)*k j = 0)
    (rows : ∀ y : V, principal d (jet (scaleTestField k) (scaleTestBrackets B) y) =
      fun j => eval (scaleTestBrackets B y) (geometricRhs d j)) (y : V) :
    (fun j => (state17 (scaleTestField k) (scaleTestBrackets B) y j : ℂ)) ∈ zeroLocus (paperIdeal d) := by
  intro P mem
  apply geometric_compatibility (U := Set.univ) isOpen_univ spec
    (e := scaleTestField k) (x := scaleTestBrackets B) _ _ _ _ (Set.mem_univ y) P (paperIdeal_le d mem)
  · intro z _ j; change ContDiffAt ℝ ∞ (fun y : V => y 0 * B j) z; exact ((contDiff_apply ℝ ℝ (0 : Fin 3)).mul contDiff_const).contDiffAt
  · intro z _ i; apply ContDiff.contDiffAt; apply contDiff_pi.mpr; intro u; exact contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2)
  · intro z _ p; exact scale_test_bracket_identity k B ann z p
  · intro z _; exact rows z

end Ericksen.AppendixJ.Integration
