import CoframeFamily
import AppendixJ.ConeDifferential

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial Matrix

/-- On the family coordinate ring the zero ideal is itself the
maximal differential prime away from the vertex. -/
theorem minimal_in_quotient {R H A : Type*} [CommRing R] [Algebra ℂ R]
    (D : H → Derivation ℂ R R) (b : A → R) {P : Ideal R} (F : PuncturedMinimal D b P) :
    PuncturedMinimal (fun i => descendStateDerivation P (D i) (F.stable i))
      (fun j => Ideal.Quotient.mk P (b j)) ⊥ := by
  haveI := F.prime
  refine ⟨Ideal.bot_prime,?_,?_,?_⟩
  · intro i x hx
    rw [Ideal.mem_bot.mp hx,map_zero]
    exact Ideal.zero_mem _
  · obtain ⟨j,h⟩ := F.avoids
    exact ⟨j,fun e => h (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp e))⟩
  · intro T _ prime stable avoids
    let J := T.comap (Ideal.Quotient.mk P)
    have inc : P ≤ J := by
      intro x hx
      change Ideal.Quotient.mk P x ∈ T
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact T.zero_mem
    have stab : StableIdeal D J := fun i x hx => stable i (Ideal.Quotient.mk P x) hx
    have eq := F.maximal J inc (Ideal.comap_isPrime _ _) stab avoids
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (eq.le (show a ∈ J from hx)))

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I
variable {P : Ideal (StateRing ⧸ I)} (c : I ∈ (paperIdeal d).minimalPrimes)
  (F : PuncturedMinimal (liftedField c) (bracketClass I) P)
local notation "Z" => P.comap (Ideal.Quotient.mk I)
include c F

/-- The Jacobian is computed from generators of the family prime,
which can have more equations than the ambient component. -/
theorem family_jacobian_fixed (spec : Spectrum d) {r : ℕ} (f : Fin r → StateRing)
    (gen : Ideal.span (Set.range f) = Z)
    {x y : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) :
    ((relationRows f).map (eval x)).rank = ((relationRows f).map (eval y)).rank := by
  let q := (Ideal.Quotient.mkₐ ℂ P).comp (Ideal.Quotient.mkₐ ℂ I)
  let D := fun i => descendStateDerivation P (liftedField c i) (F.stable i)
  have ker : Ideal.span (Set.range f) = RingHom.ker q := gen.trans (by
    ext a
    exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm)
  have act (i j) : D j (q (X i)) = q (withEuler (circuitColumns d) eulerRows i j) :=
    congrArg (Ideal.Quotient.mk P) (congrArg (fun M : Matrix (Fin 17) (Option (Fin 3)) Q => M i j)
      (component_augmented_columns c))
  have stable (k) : StableIdeal D (minorIdeal ((relationRows f).map q) k) := fun j _ h =>
    jacobian_minor_stable q f ker (D j) _ (fun i => act i j) k h
  obtain ⟨χ,a,u⟩ := family_character hx
  obtain ⟨ψ,b,v⟩ := family_character hy
  let χ' := Ideal.Quotient.liftₐ P χ (fun _ h => a h)
  let ψ' := Ideal.Quotient.liftₐ P ψ (fun _ h => b h)
  have eq := rank_constant_of_stable_minors _ _ (minimal_in_quotient _ _ F)
    _ stable χ'.toRingHom ψ'.toRingHom bot_le bot_le
    (family_nonvertex c spec hx nx χ u) (family_nonvertex c spec hy ny ψ v)
  have m : ((relationRows f).map q).map χ'.toRingHom = (relationRows f).map (eval x) := by
    ext i j; exact u _
  have n : ((relationRows f).map q).map ψ'.toRingHom = (relationRows f).map (eval y) := by
    ext i j; exact v _
  rwa [m,n] at eq

theorem family_cone_differential (spec : Spectrum d) :
    Nonempty (ConeDifferential Z (circuitColumns d)) := by
  obtain ⟨r,f,gen⟩ := finite_equations Z
  obtain ⟨x,hx,h,j,nz⟩ := closed_point_off_vertex F.prime F.avoids
  have mem : x ∈ zeroLocus Z := fun p hp => h (show Ideal.Quotient.mk I p ∈ P from hp)
  have off : x ≠ 0 := fun e => nz (congrFun e _)
  refine ⟨⟨r,f,gen,((relationRows f).map (eval x)).rank,
    fun _ hy ny => family_jacobian_fixed c F spec f gen hy ny mem off,?_⟩⟩
  let q := (Ideal.Quotient.mkₐ ℂ P).comp (Ideal.Quotient.mkₐ ℂ I)
  let D := fun i => descendStateDerivation P (liftedField c i) (F.stable i)
  have ker : Z = RingHom.ker q := by
    ext a
    exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm
  intro i j
  apply ker.ge
  apply cone_tangent q f (gen.trans ker) D _ i j
  intro n k
  exact congrArg (Ideal.Quotient.mk P)
    (congrArg (fun M : Matrix (Fin 17) (Option (Fin 3)) Q => M n k)
      (component_augmented_columns c))

end Ericksen.AppendixJ.Integration
