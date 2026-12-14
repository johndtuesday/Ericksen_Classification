import AppendixJ.QuadVariation

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {n : ℕ} {Z : Fin 17 → Poly n} {a : ℂ}

def pull (a : ℂ) (Z : Fin 17 → Poly n) (p : P) := bind₁ Z (translated a p)

/-- The first two layers after a linear substitution. The estimate is in the
polynomial ideal, before any restriction to complex points. -/
structure Expansion (a : ℂ) (Z : Fin 17 → Poly n) (p : P) (l q : Poly n) : Prop where
  first : l.IsHomogeneous 1
  second : q.IsHomogeneous 2
  small : q ∈ Section.vars n^2
  linear : ∀ y, eval y l = varC a (eval y ∘ Z) p
  square : ∀ y, eval y q = quad a (eval y ∘ Z) p
  error : pull a Z p - C (atC a p) - l - q ∈ Section.vars n^3

theorem product {p : P} {l q : Poly n} (e : Expansion a Z p l q)
    (hm : ∀ i, Z i ∈ Section.vars n) (i : Fin 17) (hi : (Z i).IsHomogeneous 1) :
    Expansion a Z (p*X i) (C (atC a p)*Z i + l*C (cylinderPoint a i))
      (l*Z i + q*C (cylinderPoint a i)) := by
  have lc : l ∈ Section.vars n := by
    have he := e.error
    have h0 : pull a Z p - C (atC a p) ∈ Section.vars n := by
      have eq : bind₁ Z (translated a p) = aeval (fun i => Z i + C (cylinderPoint a i)) p := by
        simp only [translated,bind₁_bind₁,map_add,bind₁_X_right,bind₁_C_right,aeval_eq_bind₁]
      rw [pull,eq]
      have id : aeval (fun i => (C (cylinderPoint a i) : Poly n)) p = C (atC a p) := by
        rw [atC]
        clear e he eq
        induction p using MvPolynomial.induction_on with
        | C => simp
        | add p q hp hq => simp only [map_add,hp,hq]
        | mul_X p i hp => simp [hp]
      rw [← id]
      apply polynomial_readings_congr
      intro i
      simpa using hm i
    have le : ∀ k : ℕ, 1 ≤ k → Section.vars n^k ≤ Section.vars n := by
      intro k h
      simpa using (Ideal.pow_le_pow_right (I := Section.vars n) h)
    have h := (Section.vars n).add_mem (le 3 (by decide) he) (le 2 (by decide) e.small)
    simpa using (Section.vars n).sub_mem h0 h
  refine ⟨((isHomogeneous_C (Fin n) _).mul hi).add (e.first.mul (isHomogeneous_C (Fin n) _)),
    (e.first.mul hi).add (e.second.mul (isHomogeneous_C (Fin n) _)),?_,?_,?_,?_⟩
  · apply Ideal.add_mem
    · rw [pow_two]; exact Ideal.mul_mem_mul lc (hm i)
    · exact Ideal.mul_mem_right _ _ e.small
  · intro y
    simp only [map_add,map_mul,eval_C,e.linear,var_mul,var_X,at_X,Function.comp_apply]
  · intro y
    simp only [map_add,map_mul,eval_C,e.linear,e.square,quad_mul,quad_X,var_X,at_X,
      Function.comp_apply,mul_zero,zero_add]
  · have r := (Section.vars n^3).mul_mem_right (Z i+C (cylinderPoint a i)) e.error
    have b : q*Z i ∈ Section.vars n^3 := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul e.small (hm i)
    have c := (Section.vars n^3).add_mem r b
    have eq : pull a Z (p*X i) = pull a Z p*(Z i+C (cylinderPoint a i)) := by
      simp [pull,translated]
    rw [eq,map_mul,at_X,map_mul]
    convert c using 1
    ring

theorem expand (a : ℂ) (hm : ∀ i, Z i ∈ Section.vars n)
    (hz : ∀ i, (Z i).IsHomogeneous 1) (p : P) : ∃ l q, Expansion a Z p l q := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,0,isHomogeneous_zero _ _ _,isHomogeneous_zero _ _ _,by simp,?_,?_,?_⟩
    · simp [varC]
    · simp [quad_C]
    · simp [pull,translated,atC]
  | add p q hp hq =>
    obtain ⟨l,t,h⟩ := hp
    obtain ⟨m,v,k⟩ := hq
    refine ⟨l+m,t+v,h.first.add k.first,h.second.add k.second,Ideal.add_mem _ h.small k.small,
      fun y => by rw [map_add,h.linear,k.linear,map_add],
      fun y => by rw [map_add,h.square,k.square,map_add],?_⟩
    have u := (Section.vars n^3).add_mem h.error k.error
    simp only [pull,translated,map_add] at *
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact u
  | mul_X p i hp =>
    obtain ⟨l,t,h⟩ := hp
    exact ⟨_,_,product h hm i (hz i)⟩

end
end Ericksen.AppendixJ.Quadratic
