import AppendixJ.SecantRows

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (G : GenericSlice K Z)
  {x : Fin 17 → ℂ} {q : Fin 17} (y : OnSlice Z (eval x) q)

theorem GenericSlice.local_presentation (a : G.ring q x) :
    ∃ n d : P, IsUnit ((G.regular y).ψ d) ∧ a * (G.regular y).ψ d = (G.regular y).ψ n := by
  obtain ⟨_,n,d,nd,h,_⟩ := a.property
  refine ⟨n,d,(G.regular y).units _ ?_,Subtype.ext h⟩
  exact fun z => nd ((DFunLike.congr_fun (G.regular y).residue d).symm.trans z)

include y in
theorem GenericSlice.local_noetherian : IsNoetherianRing (G.ring q x) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let ψ := (G.regular y).ψ
  have e : Ideal.map ψ (I.comap ψ) = I := by
    refine le_antisymm Ideal.map_comap_le ?_
    intro a ha
    obtain ⟨n,d,u,h⟩ := G.local_presentation y a
    obtain ⟨v,hv⟩ := u.exists_right_inv
    have mem : n ∈ I.comap ψ := show ψ n ∈ I from h ▸ I.mul_mem_right (ψ d) ha
    have t := (Ideal.map ψ (I.comap ψ)).mul_mem_right v (Ideal.mem_map_of_mem ψ mem)
    change ψ n * v ∈ _ at t
    rwa [show ψ n = a * ψ d from h.symm,mul_assoc,hv,mul_one] at t
  rw [← e]
  exact ((isNoetherianRing_iff_ideal_fg P).mp inferInstance (I.comap ψ)).map ψ

noncomputable def GenericSlice.uniformizer (j : Fin 17) : G.ring q x :=
  (G.regular y).ψ (centeredReading x j)

theorem GenericSlice.uniformizer_zero (j : Fin 17) :
    (G.regular y).ρ (G.uniformizer y j) = 0 := by
  exact (DFunLike.congr_fun (G.regular y).residue _).trans (by simp [centeredReading,GenericSlice.regular])

theorem GenericSlice.uniformizer_nonzero (A : ConeDifferential Z B)
    (T : TangentFrame A (G.localMap q) q) (gen : PolynomialFractions G.φ) (i : Fin A.dim) :
    G.uniformizer y (T.s i) ≠ 0 := by
  let H := G.switchPivot y
  obtain ⟨D,h⟩ := slice_basis_derivations H A (G.chart_fractions y gen) T
  intro zero
  have e : H.φ (centeredReading x (T.s i)) = 0 := congrArg Subtype.val zero
  have b : H.φ (X (T.s i)) = algebraMap ℂ K (x (T.s i)) := by
    rw [centeredReading,map_sub] at e
    exact (sub_eq_zero.mp e).trans (H.φ.commutes _)
  have a := h i (T.s i)
  rw [b,(D i).map_algebraMap,T.dual,Pi.single_eq_same] at a
  exact zero_ne_one a

theorem regular_polynomial_ratio {t : K}
    (reg : ∀ j, G.localMap q (centeredReading x j) / t ∈ G.ring q x)
    (f : P) (z : eval x f = 0) : G.localMap q f / t ∈ G.ring q x := by
  obtain ⟨a,h,_⟩ := secant_row x f
  rw [z,map_zero,sub_zero] at h
  rw [← h,dotProduct,map_sum,Finset.sum_div]
  apply Subring.sum_mem
  intro j _
  rw [map_mul,mul_div_assoc]
  exact (G.ring q x).mul_mem (localPolynomial (G.localMap q) (eval x) _).property (reg j)

/-- For the curve, the chosen centered coordinate generates the
entire residue kernel, including functions presented as fractions. -/
theorem GenericSlice.parameter_divides (A : ConeDifferential Z B)
    (V : TangentFrame A (eval x) q) (one : A.dim = 1) (i : Fin A.dim)
    (nz : G.uniformizer y (V.s i) ≠ 0) (a : G.ring q x) (z : (G.regular y).ρ a = 0) :
    G.uniformizer y (V.s i) ∣ a := by
  let U := G.regular y
  let t := G.uniformizer y (V.s i)
  have nt : (t : K) ≠ 0 := fun h => nz (Subtype.ext h)
  obtain ⟨n,d,u,h⟩ := G.local_presentation y a
  have van : eval x n = 0 := by
    exact (DFunLike.congr_fun U.residue n).symm.trans (by
      change (G.regular y).ρ ((G.regular y).ψ n) = 0
      rw [← h,map_mul,z,zero_mul])
  have r := regular_polynomial_ratio G (regular_secant_ratios G y A V one i nt) n van
  let b : G.ring q x := ⟨G.localMap q n / t,r⟩
  have e : t * b = U.ψ n := Subtype.ext (mul_div_cancel₀ _ nt)
  obtain ⟨w,hw⟩ := u.exists_right_inv
  exact ⟨b*w,by change a = t * (b*w); rw [← mul_assoc,e,← h,mul_assoc,hw,mul_one]⟩

end Ericksen.AppendixJ
