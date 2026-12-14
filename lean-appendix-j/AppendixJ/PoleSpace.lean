import AppendixJ.CurveApproximation

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open LinearMap Module
variable {Y K : Type} [Field K] [Algebra ℂ K] {O : Y → Subring K}
  (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) (h : K)

/-- Rational functions regular off S, divided by h^n and embedded diagonally. -/
def shiftedSpace (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) (h : K) (n : ℕ) :
    Submodule ℂ (↥S → K) where
  carrier := {v | ∃ b : K, (∀ y ∉ S, h^n * b ∈ O y) ∧ ∀ i, v i = b}
  zero_mem' := ⟨0,fun y _ => by rw [mul_zero]; exact (O y).zero_mem,fun _ => rfl⟩
  add_mem' := by
    rintro v w ⟨a,p,hv⟩ ⟨b,q,hw⟩
    exact ⟨a+b,fun y hy => by rw [mul_add]; exact (O y).add_mem (p y hy) (q y hy),
      fun i => by rw [Pi.add_apply,hv,hw]⟩
  smul_mem' := by
    rintro c v ⟨a,p,hv⟩
    exact ⟨c • a,fun y hy => by
      rw [Algebra.smul_def,mul_left_comm]
      exact (O y).mul_mem ((U y).scalar c) (p y hy),fun i => by rw [Pi.smul_apply,hv]⟩

def selectedCoordinates (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) :=
  fun i : ↥S => U i.val

theorem shiftedSpace_stable (n : ℕ) {a : K} (away : ∀ y ∉ S, a ∈ O y)
    (v : ↥S → K) (hv : v ∈ shiftedSpace U S h n) :
    scalarAction ↥S a v ∈ shiftedSpace U S h n := by
  obtain ⟨b,p,e⟩ := hv
  exact ⟨a*b,fun y hy => by rw [mul_left_comm]; exact (O y).mul_mem (away y hy) (p y hy),
    fun i => congrArg (a * ·) (e i)⟩

theorem shiftedSpace_increase (off : ∀ y ∉ S, h ∈ O y) {n m : ℕ} (le : n ≤ m) :
    shiftedSpace U S h n ≤ shiftedSpace U S h m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rintro v ⟨a,p,e⟩
  exact ⟨a,fun y hy => by
    rw [pow_add,mul_comm (h^n),mul_assoc]
    exact (O y).mul_mem ((O y).pow_mem (off y hy) k) (p y hy),e⟩

theorem fg_from_two_maps {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] (L : Submodule ℂ V)
    (p : V →ₗ[ℂ] W) (fin : FiniteImage p) (j : V →ₗ[ℂ] X) (inj : Function.Injective j)
    (M : Submodule ℂ X) (fg : M.FG) (ker : ∀ v ∈ L, p v = 0 → j v ∈ M) : L.FG := by
  haveI := (Submodule.fg_iff_finiteDimensional _).mp fin
  haveI := (Submodule.fg_iff_finiteDimensional _).mp fg
  obtain ⟨r,e⟩ := M.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr M.subtype_injective)
  let u := (p.rangeRestrict.prod (r.comp j)).comp L.subtype
  rw [Submodule.fg_iff_finiteDimensional]
  apply FiniteDimensional.of_injective u
  rw [injective_iff_map_eq_zero]
  intro x hx
  have zero : p x = 0 := congrArg Subtype.val (congrArg Prod.fst hx)
  let z : M := ⟨_,ker x x.property zero⟩
  have zr : r (j x) = z := DFunLike.congr_fun e z
  have eq : z = 0 := zr.symm.trans (congrArg Prod.snd hx)
  exact Subtype.ext (inj ((show j x = 0 from congrArg Subtype.val eq).trans (map_zero j).symm))

/-- The kernel of the principal-parts map consists of constants after
multiplication by h^n. No dimension formula for divisors is assumed. -/
theorem shiftedSpace_finite (nz : h ≠ 0)
    (constant : ∀ b : K, (∀ y, b ∈ O y) → ∃ c : ℂ, algebraMap ℂ K c = b) (n : ℕ) :
    ((shiftedSpace U S h n).comap (regularInclusion (selectedCoordinates U S))).FG := by
  let W := selectedCoordinates U S
  refine fg_from_two_maps _ _ (blockPolar_finite W (h^n)) _ (regularInclusion_inj W)
    _ (Submodule.fg_span_singleton (fun _ : ↥S => (h^n)⁻¹)) ?_
  rintro x ⟨b,p,e⟩ z
  obtain ⟨c,eq⟩ := constant (h^n*b) (fun y => by
    by_cases hy : y ∈ S
    · have w := (blockPolar_zero W _ x).mp z ⟨y,hy⟩
      have a : (x ⟨y,hy⟩ : K) = b := e ⟨y,hy⟩
      rw [a] at w
      exact w
    · exact p y hy)
  rw [Submodule.mem_span_singleton]
  refine ⟨c,funext fun i => ?_⟩
  change c • (h^n)⁻¹ = regularInclusion W x i
  rw [Algebra.smul_def,eq,e,mul_comm _ b,mul_inv_cancel_right₀ (pow_ne_zero _ nz)]

end Ericksen.AppendixJ
