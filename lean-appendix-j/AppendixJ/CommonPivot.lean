import AppendixJ.LocalValues

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K I : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}

/-- Avoid finitely many forbidden scalars. -/
theorem avoid_scalars [Finite I] (bad : I → ℂ → Prop)
    (unique : ∀ i a b, bad i a → bad i b → a = b) : ∃ c, ∀ i, ¬bad i c := by
  have fin : (⋃ i, {z | bad i z}).Finite :=
    Set.finite_iUnion fun i => Set.Subsingleton.finite (fun a ha b hb => unique i a b ha hb)
  by_contra! h
  apply Set.infinite_univ (α := ℂ)
  exact fin.subset (fun c _ => Set.mem_iUnion.mpr (h c))

/-- All local scalar evaluations agreeing on constants coincide. -/
theorem ResidueCoordinate.value_eq {O : Subring K} (U : ResidueCoordinate O)
    (ρ : O →+* ℂ) (fix : ∀ c, ρ ⟨_,U.scalar c⟩ = c) (x : O) :
    U.val x = ρ x := by
  have e : U.val (x-⟨_,U.scalar (ρ x)⟩) = 0 := by
    by_contra n
    exact ((U.unit _ n).map ρ).ne_zero (by rw [map_sub,fix,sub_self])
  rwa [map_sub,U.fixes,sub_eq_zero] at e

variable (G : GenericSlice K Z)

noncomputable def GenericSlice.pivotFactor (y : ProjectiveReading Z) := (G.φ (X y.q))⁻¹

variable (U : ∀ y : ProjectiveReading Z, ResidueCoordinate (G.ring y.q y.x))

theorem GenericSlice.normalized_value (y : ProjectiveReading Z) (j : Fin 17) :
    (U y).AtValue (G.pivotFactor y ^ cylinderWeight j * G.φ (X j)) (y.x j) := by
  let W := G.regular y.slice
  have e : G.pivotFactor y ^ cylinderWeight j * G.φ (X j) = (W.ψ (X j) : K) :=
    (orbit_variable _ _ j).symm
  rw [e]
  exact ⟨(W.ψ _).property,((U y).value_eq W.ρ (G.scalar_value y) (W.ψ _)).trans
    ((DFunLike.congr_fun W.residue _).trans (eval_X _))⟩

/-- A linear combination of bracket coordinates can be used at any
specified finite set of readings. -/
theorem GenericSlice.common_pivot (S : Finset (ProjectiveReading Z)) :
    ∃ (p : K) (d : ProjectiveReading Z → ℂ),
      (∀ y, (U y).AtValue (G.pivotFactor y * p) (d y)) ∧ ∀ y ∈ S, d y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 0,fun y => by rw [mul_zero]; exact (U y).at_zero,by simp⟩
  | insert z S _ ih =>
    obtain ⟨p,d,h,n⟩ := ih
    obtain ⟨c,hc⟩ := avoid_scalars
      (fun (y : ↥(insert z S)) c => d y + c * y.val.x z.q = 0) (by
        intro y a b ha hb
        apply mul_right_cancel₀ (show y.val.x z.q ≠ 0 from by
          rcases Finset.mem_insert.mp y.property with e|m
          · rw [e,z.normalized]; exact one_ne_zero
          · intro zero
            rw [zero,mul_zero,add_zero] at ha
            exact n _ m ha)
        exact add_left_cancel (ha.trans hb.symm))
    refine ⟨p+algebraMap ℂ K c * G.φ (X z.q),fun y => d y + c*y.x z.q,fun y => ?_,
      fun y hy => hc ⟨y,hy⟩⟩
    have e := G.normalized_value U y z.q
    rw [z.slice.weight,pow_one] at e
    rw [mul_add,mul_left_comm (G.pivotFactor y)]
    exact (h y).add (((U y).at_const c).mul e)

theorem GenericSlice.separate_pair (S : Finset (ProjectiveReading Z)) (x y : ProjectiveReading Z)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ a : K, (∀ z ∈ S, a ∈ G.ring z.q z.x) ∧ (U x).AtValue a 1 ∧ (U y).AtValue a 0 := by
  obtain ⟨p,d,h,n⟩ := G.common_pivot U S
  let w := fun (z : ProjectiveReading Z) (j : Fin 17) => z.x j / d z ^ cylinderWeight j
  have sep : ∃ j, w x j ≠ w y j := by
    by_contra! eq
    let u := Units.mk0 (d y / d x) (div_ne_zero (n y hy) (n x hx))
    apply ne
    refine (x.unique_scale y u ?_).2
    funext j
    change y.x j = (d y / d x)^cylinderWeight j * x.x j
    have e := eq j
    unfold w at e
    rw [div_pow,div_mul_eq_mul_div]
    exact (eq_div_iff (pow_ne_zero _ (n x hx))).mpr
      (by have u' := (div_eq_div_iff (pow_ne_zero _ (n x hx)) (pow_ne_zero _ (n y hy))).mp e
          rw [mul_comm (d y ^ _)]
          exact u'.symm)
  obtain ⟨j,hj⟩ := sep
  let a := G.φ (X j) / p ^ cylinderWeight j
  have val (z : ProjectiveReading Z) (hz : z ∈ S) : (U z).AtValue a (w z j) := by
    have e := (G.normalized_value U z j).div ((h z).pow (cylinderWeight j))
      (pow_ne_zero _ (n z hz))
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (show G.pivotFactor z ≠ 0 from inv_ne_zero (G.survives z.slice)))] at e
    exact e
  let f := (a - algebraMap ℂ K (w y j)) / algebraMap ℂ K (w x j - w y j)
  have v (z : ProjectiveReading Z) (hz : z ∈ S) :
      (U z).AtValue f ((w z j - w y j) / (w x j - w y j)) :=
    ((val z hz).sub ((U z).at_const _)).div ((U z).at_const _) (sub_ne_zero.mpr hj)
  exact ⟨f,fun z hz => (v z hz).mem,by simpa [div_self (sub_ne_zero.mpr hj)] using v x hx,
    by simpa using v y hy⟩

end Ericksen.AppendixJ
