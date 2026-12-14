import AppendixJ.SliceDimension
import AppendixJ.JacobianAtPoint

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open Matrix Module LinearMap MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (C : ConeDifferential Z B)

omit [Algebra ℂ K] in
/-- One independent Euler direction is lost in the normalized chart. -/
theorem cone_tangent_count {L : Type} [Field L] {ψ : P →+* L} {p : Fin 17}
    (x : OnSlice Z ψ p) (q : P →+* K) (hit : Z ≤ RingHom.ker q) (nz : ∃ i, q (X i) ≠ 0) :
    finrank K (ker (C.jac q).mulVecLin) = C.dim + 1 := by
  have h := tangent_count _ p _ (C.euler_tangent ψ x.hit) x.euler
  rw [C.field_rank ψ x.hit x.off,slice_dimension C x] at h
  have e : (C.jac q).rank + finrank K (ker (C.jac q).mulVecLin) = Fintype.card (Fin 17) := by
    rw [← finrank_pi K]
    exact (C.jac q).mulVecLin.finrank_range_add_finrank_ker
  rw [C.field_rank q hit nz] at e
  exact Nat.add_left_cancel (e.trans h.symm)

/-- On the affine cone the kernel already consists of genuine field
directions, since the generic point has exactly the family ideal. -/
theorem cone_transcendence_basis (φ : P →ₐ[ℂ] K) (gen : PolynomialFractions φ)
    (eq : RingHom.ker φ.toRingHom = Z) {m : ℕ} (dim : finrank K (ker (C.jac φ.toRingHom).mulVecLin) = m) :
    ∃ s : Fin m → Fin 17, IsTranscendenceBasis ℂ (fun i => φ (X (s i))) := by
  let W := ker (C.jac φ.toRingHom).mulVecLin
  obtain ⟨s,h⟩ := choose_readings (K := K) (N := Fin 17) (V := ↥W)
    W.subtype (fun _ _ hv => Subtype.ext hv) dim
  let L := (LinearMap.funLeft K K s).comp W.subtype
  have inj : Function.Injective L := by
    intro v w e
    apply sub_eq_zero.mp
    exact h (v-w) (fun j => sub_eq_zero.mpr (congrFun e j))
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
      (V := ↥W) (V₂ := Fin m → K) (f := L)
      (dim.trans (show m = finrank K (Fin m → K) by rw [finrank_pi,Fintype.card_fin]))).mp inj
  choose v hv using fun j : Fin m => sur (Pi.single j 1)
  choose D hd using fun j => extend_reading_slope φ (v j).val gen
    (fun f z => tangent_all_equations C φ eq.ge _ (v j).property (eq.le z))
  refine ⟨s,isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨independent_of_dual_derivations _ D (fun i j => (hd i _).trans (congrFun (hv i) j)),?_⟩⟩
  exact separating_axes_algebraic φ gen C eq.ge s
    (fun u tan _ zero => congrArg Subtype.val (h ⟨u,tan⟩ zero))

noncomputable def coneGeneric (I : Ideal P) [I.IsPrime] : P →ₐ[ℂ] FractionRing (P ⧸ I) :=
  (IsScalarTower.toAlgHom ℂ (P ⧸ I) _).comp (Ideal.Quotient.mkₐ ℂ I)

theorem coneGeneric_kernel (I : Ideal P) [I.IsPrime] :
    RingHom.ker (coneGeneric I).toRingHom = I := by
  ext f
  change algebraMap (P ⧸ I) (FractionRing (P ⧸ I)) (Ideal.Quotient.mk I f) = 0 ↔ _
  rw [_root_.map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]

theorem coneGeneric_fractions (I : Ideal P) [I.IsPrime] : PolynomialFractions (coneGeneric I) := by
  intro z
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := P ⧸ I) z
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
  have nz : algebraMap (P ⧸ I) (FractionRing (P ⧸ I)) (Ideal.Quotient.mk I g) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb)
  exact ⟨f,g,nz,div_mul_cancel₀ _ nz⟩

end Ericksen.AppendixJ
