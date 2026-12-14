import AppendixJ.BracketOpen

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 270000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}

variable (G : GenericSlice K Z)

theorem BracketSection.origin {f : P} (h : BracketSection f) : eval 0 f ≠ 1 := by
  intro e
  have z : scale cylinderWeight (-1 : ℂˣ) (0 : Fin 17 → ℂ) = 0 := by
    funext i
    simp [scale]
  have a := h.rescale 0 (-1)
  rw [z,e] at a
  norm_num at a

/-- A maximal ideal in the normalized chart has a complex point
on the cone. The normalizing section there has value one. -/
theorem GenericSlice.section_point {f : P} (wt : BracketSection f) (nz : G.φ f ≠ 0)
    (M : Ideal (G.sectionRing (G.φ f))) (hm : M.IsMaximal) :
    ∃ x ∈ zeroLocus Z, eval x f = 1 ∧
      ∀ g, (G.sectionMap (G.φ f)).rangeRestrict g ∈ M → eval x g = 0 := by
  let π := (G.sectionMap (G.φ f)).rangeRestrict
  let I := M.comap π
  have ne : I ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one _).mpr
    intro h
    have a : π 1 ∈ M := h
    rw [map_one] at a
    exact (Ideal.ne_top_iff_one M).mp hm.ne_top a
  have pt : ∃ x, x ∈ zeroLocus I := by
    by_contra! none
    have mem : (1 : P) ∈ vanishingIdeal (zeroLocus I) := fun x hx => (none x hx).elim
    rw [vanishingIdeal_zeroLocus_eq_radical] at mem
    exact ne (Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr mem))
  obtain ⟨x,hx⟩ := pt
  have ker (g : P) (e : G.sectionMap (G.φ f) g = 0) : eval x g = 0 := by
    have eq : π g = 0 := Subtype.ext e
    exact hx g (show π g ∈ M from eq.symm ▸ M.zero_mem)
  refine ⟨x,fun g hg => ker g ((G.dense g).mp hg _ (inv_ne_zero nz)),?_,fun g hg => hx g hg⟩
  have val : G.sectionMap (G.φ f) f = 1 := (wt G.φ _).trans (inv_mul_cancel₀ nz)
  have a := ker (f - 1) (by rw [map_sub,val,map_one,sub_self])
  rwa [map_sub,map_one,sub_eq_zero] at a

/-- Transport evaluation to the project's chosen representative. -/
theorem GenericSlice.section_evaluation {f : P} (wt : BracketSection f)
    (x : Fin 17 → ℂ) (hx : eval x f = 1)
    (y : ProjectiveReading Z) (u : ℂˣ) (e : y.x = scale cylinderWeight u x) :
    ∃ v : G.ring y.q y.x, (v : K) = ((G.φ (X y.q))⁻¹ * G.φ f)⁻¹ ∧
      ∀ g : P, ∃ b : G.ring y.q y.x, (b : K) = G.sectionMap (G.φ f) g ∧
        (G.regular y.slice).ρ b = eval x g := by
  let T := G.regular y.slice
  have val (g : P) : T.ρ (T.ψ g) = eval y.x g := DFunLike.congr_fun T.residue g
  have atf : T.ρ (T.ψ f) = u := by rw [val,e,wt.rescale,hx,mul_one]
  obtain ⟨v,hv⟩ := (T.units _ (atf.symm ▸ u.ne_zero)).exists_right_inv
  have a : (G.φ (X y.q))⁻¹ * G.φ f * (v : K) = 1 := by
    rw [← wt G.φ]
    exact congrArg Subtype.val hv
  have ve := (inv_eq_of_mul_eq_one_right a).symm
  have b := congrArg T.ρ hv
  rw [map_mul,atf,map_one] at b
  refine ⟨v,ve,fun g => ?_⟩
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine ⟨T.ψ (C c),?_,?_⟩
    · exact ((orbitEval G.φ (G.φ (X y.q))⁻¹).commutes c).trans
        ((orbitEval G.φ (G.φ f)⁻¹).commutes c).symm
    · rw [val,eval_C,eval_C]
  | add g h hg hh =>
    obtain ⟨r,hr,er⟩ := hg
    obtain ⟨s,hs,es⟩ := hh
    exact ⟨r+s,by rw [Subring.coe_add,hr,hs,map_add],by rw [map_add,er,es,map_add]⟩
  | mul_X g i hg =>
    obtain ⟨r,hr,er⟩ := hg
    refine ⟨r * (v ^ cylinderWeight i * T.ψ (X i)),?_,?_⟩
    · rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,hr,ve,map_mul,G.section_variable _ y]
      rfl
    · rw [map_mul,map_mul,map_pow,er,val,eval_X,congrFun e i,scale,← mul_assoc ((G.regular y.slice).ρ v ^ _),← mul_pow,
        mul_comm (T.ρ v),b,one_pow,one_mul,map_mul,eval_X]

end Ericksen.AppendixJ
