import AppendixJ.TwistLift

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}

noncomputable def squareIndex (i j : Fin m) (n : ℕ) (p : Fin n × Fin n) : Fin m →₀ ℕ :=
  Finsupp.single i p.1.val + Finsupp.single j p.2.val

theorem squareIndex_injective {i j : Fin m} (ne : i ≠ j) (n : ℕ) :
    Function.Injective (squareIndex i j n) := by
  intro x y e
  have a := DFunLike.congr_fun e i
  have b := DFunLike.congr_fun e j
  simp [squareIndex,Finsupp.single_apply,ne,Ne.symm ne] at a b
  exact Prod.ext (by omega) (by omega)

/-- Two independent ratios give a square of linearly independent
monomials. Multiplication by the common denominator preserves it. -/
theorem independent_square {t : Fin m → K} (ind : AlgebraicIndependent ℂ t)
    {i j : Fin m} (ne : i ≠ j) (n : ℕ) {c : K} (nc : c ≠ 0) :
    LinearIndependent ℂ (fun p : Fin n × Fin n =>
      c * ((t i)^p.1.val * (t j)^p.2.val)) := by
  let f := (aeval t : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K).toLinearMap
  have inj : Function.Injective f := ind
  have a := (basisMonomials (Fin m) ℂ).linearIndependent.comp _ (squareIndex_injective ne n)
  have b := a.map' f (LinearMap.ker_eq_bot.mpr inj)
  have h : Function.Injective (LinearMap.mulLeft ℂ c) := fun _ _ e => mul_left_cancel₀ nc e
  have g := b.map' (LinearMap.mulLeft ℂ c) (LinearMap.ker_eq_bot.mpr h)
  have one (k : ℕ) : (monomial (Finsupp.single i k) (1:ℂ)) = X i ^ k := by
    simpa using (monomial_add_single (s := (0 : Fin m →₀ ℕ)) (a := (1:ℂ)) (n := i) (e := k))
  simpa only [f,Function.comp_def,coe_basisMonomials,squareIndex,monomial_add_single,
    one,AlgHom.toLinearMap_apply,map_mul,map_pow,aeval_X,LinearMap.mulLeft_apply] using g

variable {Z : Ideal (MvPolynomial (Fin 17) ℂ)} {G : GenericSlice K Z}
  (π : FiniteBracketMap G m)

theorem FiniteBracketMap.ratio_square_mem (i j : Fin m) (n a b : ℕ) (h : a+b ≤ n) :
    G.φ (π.f 0)^n * (sectionRatios G π.f i ^ a * sectionRatios G π.f j ^ b)
      ∈ gradeImage G n := by
  have pw (k : Fin (m+1)) (d : ℕ) : G.φ (π.f k)^d ∈ gradeImage G d := by
    rw [← map_pow]
    apply gradeImage_mem
    simpa using (π.system.linear k).pow d
  let e := n-(a+b)
  have eq : n = e+(a+b) := by unfold e; omega
  have mem := gradeImage_product G (pw 0 e)
    (gradeImage_product G (pw i.succ a) (pw j.succ b))
  rw [← eq] at mem
  have fac : G.φ (π.f 0)^n = G.φ (π.f 0)^e * (G.φ (π.f 0)^a * G.φ (π.f 0)^b) := by
    rw [eq,pow_add,pow_add]
  rw [fac]
  convert mem using 1
  unfold sectionRatios
  rw [div_pow,div_pow]
  field_simp [π.nz 0]
  ring

end Ericksen.AppendixJ
