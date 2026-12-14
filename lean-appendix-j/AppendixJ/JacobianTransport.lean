import AppendixJ.FrameMinorIdeal
import AppendixJ.MinorRank
import Mathlib.RingTheory.Polynomial.Basic

set_option maxHeartbeats 1100000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
variable {k n R : Type*} [Field k] [Fintype n] [DecidableEq n]
  [CommRing R] [Algebra k R] {r : ℕ}
local notation "A" => MvPolynomial n k

/-- Affine Jacobian, with one row for each generator of the ideal. -/
noncomputable def relationRows (f : Fin r → A) : Matrix (Fin r) n A :=
  fun i j => pderiv j (f i)

omit [DecidableEq n] in
theorem finite_equations (Z : Ideal A) :
    ∃ (r : ℕ) (f : Fin r → A), Ideal.span (Set.range f) = Z := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian Z
  let e := s.equivFin.symm
  refine ⟨s.card,fun i => (e i).val,?_⟩
  have h : Set.range (fun i => (e i).val) = ↑s := by
    ext p
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property,fun hp =>
      ⟨e.symm ⟨p,hp⟩,by simp⟩⟩
  rw [h]
  exact hs

variable (qMap : MvPolynomial n k →ₐ[k] R) (f : Fin r → MvPolynomial n k)

omit [Fintype n] [DecidableEq n] in
/-- Taking differentials kills the derivatives of the coefficients of a
relation modulo the ideal. The same coefficients work for every column. -/
theorem relation_differentials (gen : Ideal.span (Set.range f) = RingHom.ker qMap)
    {p : A} (hp : qMap p = 0) :
    ∃ u : Fin r → R, ∀ j, qMap (pderiv j p) = ∑ i, u i * qMap (pderiv j (f i)) := by
  have mem : p ∈ Ideal.span (Set.range f) := gen.symm ▸ RingHom.mem_ker.mpr hp
  clear hp
  induction mem using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨Pi.single i 1,fun j => by simp [Pi.single_apply]⟩
  | zero => exact ⟨0,fun j => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨u,a⟩ := hp
    obtain ⟨v,b⟩ := hq
    exact ⟨u+v,fun j => by simp [a,b,add_mul,Finset.sum_add_distrib]⟩
  | smul a p hp ih =>
    obtain ⟨u,b⟩ := ih
    have h : qMap p = 0 := RingHom.mem_ker.mp (gen ▸ hp)
    exact ⟨qMap a • u,fun j => by
      simp [Derivation.leibniz,smul_eq_mul,h,b,Finset.mul_sum,mul_assoc]⟩

theorem polynomial_commutes (D : Derivation k R R) (δ : Derivation k A A)
    (act : ∀ i : n, D (qMap (X i)) = qMap (δ (X i))) (p : A) :
    D (qMap p) = qMap (δ p) := by
  have e := quotient_polynomial_chain (AlgHom.id k A) δ p
  simp only [AlgHom.id_apply] at e
  rw [quotient_polynomial_chain qMap D,e]
  simp only [map_sum,map_mul,act]

theorem derivative_commutation (δ : Derivation k A A) (p : A) (j : n) :
    δ (pderiv j p) = pderiv j (δ p) + ∑ i, pderiv i p * (-pderiv j (δ (X i))) := by
  have h := quotient_polynomial_chain (AlgHom.id k A) ⁅δ,pderiv j⁆ p
  simp only [AlgHom.id_apply,Derivation.commutator_apply,pderiv_X,Pi.single_apply,
    apply_ite δ,Derivation.map_one_eq_zero,map_zero,ite_self,zero_sub] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The motion of the Jacobian is a row operation from differentiated
relations plus a column operation from the ambient vector field. -/
theorem jacobian_minor_stable (gen : Ideal.span (Set.range f) = RingHom.ker qMap)
    (D : Derivation k R R) (v : n → A) (act : ∀ i : n, D (qMap (X i)) = qMap (v i))
    (s : ℕ) {a : R} (ha : a ∈ minorIdeal ((relationRows f).map qMap) s) :
    D a ∈ minorIdeal ((relationRows f).map qMap) s := by
  let δ := mkDerivation k v
  have comm := polynomial_commutes qMap D δ (by simpa [δ] using act)
  have z (i : Fin r) : qMap (f i) = 0 := RingHom.mem_ker.mp
    (gen ▸ (Ideal.subset_span (Set.mem_range_self i) : f i ∈ Ideal.span (Set.range f)))
  choose u hu using fun i => relation_differentials qMap f gen (p := δ (f i))
    (by rw [← comm,z,map_zero])
  let L : Matrix (Fin r) (Fin r) R := u
  let T : Matrix n n R := fun i j => qMap (-pderiv j (δ (X i)))
  apply minor_ideal_stable D _ L T _ s ha
  intro i j
  change D (qMap (pderiv j (f i))) = _
  rw [comm,derivative_commutation,map_add,hu,map_sum]
  simp only [map_mul,Matrix.mul_apply,L,T,Matrix.map_apply,relationRows]

end Ericksen.AppendixJ
