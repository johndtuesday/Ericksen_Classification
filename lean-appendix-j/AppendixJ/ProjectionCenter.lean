import AppendixJ.ProjectionSystem

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

/-- A nonzero polynomial does not vanish everywhere over ℂ. The
extra factor X₀ allows the center to be normalized at its first entry. -/
theorem center_outside {p : MvPolynomial (Fin (n+1)) ℂ} (hp : p ≠ 0) :
    ∃ a : Fin (n+1) → ℂ, a 0 ≠ 0 ∧ eval a p ≠ 0 := by
  by_contra! bad
  have mem : X 0 * p ∈ vanishingIdeal (zeroLocus (⊥ : Ideal (MvPolynomial (Fin (n+1)) ℂ))) := by
    intro x _
    rw [map_mul,eval_X]
    by_cases e : x 0 = 0
    · rw [e,zero_mul]
    · rw [bad x e,mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical,(Ideal.bot_prime).radical] at mem
  exact mul_ne_zero (X_ne_zero _) hp mem

theorem polynomial_relation {f : Fin n → P}
    (large : Algebra.trdeg ℂ (P ⧸ Z) < n) :
    ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧ aeval f p ∈ Z := by
  let ψ := Ideal.Quotient.mkₐ ℂ Z
  have dep : ¬ AlgebraicIndependent ℂ (fun i => ψ (f i)) := by
    intro ind
    exact (not_le_of_gt large) (by simpa using ind.cardinalMk_le_trdeg)
  rw [algebraicIndependent_iff] at dep
  push_neg at dep
  obtain ⟨p,h,hp⟩ := dep
  have e : ψ.comp (aeval f) = aeval (fun i => ψ (f i)) := by ext; simp
  refine ⟨p,hp,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change ψ (aeval f p) = 0
  rw [← AlgHom.comp_apply,e,h]

theorem missing_bracket_value (f : Fin (n+1) → P)
    (large : Algebra.trdeg ℂ (P ⧸ Z) < ↑(n+1 : ℕ)) :
    ∃ a : Fin (n+1) → ℂ, a 0 ≠ 0 ∧
      ∀ x ∈ zeroLocus Z, ¬ ∀ i, eval x (f i) = a i := by
  obtain ⟨p,hp,mem⟩ := polynomial_relation (f := f) large
  obtain ⟨a,ha,no⟩ := center_outside hp
  refine ⟨a,ha,fun x hx he => no ?_⟩
  have e : (aeval x).comp (aeval f) = aeval a := by
    ext i
    simpa using he i
  have h : aeval x (aeval f p) = 0 := by simpa using hx _ mem
  rw [← AlgHom.comp_apply,e] at h
  simpa using h

variable (G : GenericSlice K Z)
include G

/-- Project away from an omitted value. If the new sections vanished
together, rescaling would hit the center or the original list would
vanish together. The second possibility forces the cone vertex. -/
theorem project_one_bracket {f : Fin (n+1) → P} (sys : BracketSystem Z f)
    (large : Algebra.trdeg ℂ (P ⧸ Z) < ↑(n+1 : ℕ)) :
    ∃ g : Fin n → P, BracketSystem Z g := by
  obtain ⟨a,ha,miss⟩ := missing_bracket_value f large
  let g : Fin n → P := fun i => f i.succ - C (a i.succ / a 0) * f 0
  refine ⟨g,fun i => weight_difference (sys.linear _) (sys.linear _) _,
    fun i => bracket_difference (sys.scales _) (sys.scales _) _,?_⟩
  intro x hx h
  have eq (i : Fin (n+1)) : eval x (f i) = a i / a 0 * eval x (f 0) := by
    cases i using Fin.cases with
    | zero => rw [div_self ha,one_mul]
    | succ i =>
      have e := h i
      unfold g at e
      rwa [map_sub,map_mul,eval_C,sub_eq_zero] at e
  by_cases hz : eval x (f 0) = 0
  · exact sys.detects x hx (fun i => by rw [eq i,hz,mul_zero])
  let u := Units.mk0 (a 0 / eval x (f 0)) (div_ne_zero ha hz)
  exfalso
  apply miss _ (G.closed_scale x hx u)
  intro i
  rw [BracketSection.rescale (sys.scales i),eq i]
  change a 0 / eval x (f 0) * _ = _
  field_simp
  ring

theorem reduce_brackets {f : Fin n → P} (sys : BracketSystem Z f)
    (dim : Algebra.trdeg ℂ (P ⧸ Z) ≤ m) (bound : m ≤ n) :
    ∃ g : Fin m → P, BracketSystem Z g := by
  induction n, bound using Nat.le_induction with
  | base => exact ⟨f,sys⟩
  | succ k hk ih =>
    have large : Algebra.trdeg ℂ (P ⧸ Z) < ↑(k+1 : ℕ) :=
      dim.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hk)
    obtain ⟨g,hg⟩ := project_one_bracket G sys large
    exact ih hg

theorem projection_system [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}
    (A : ConeDifferential Z B) (cover : CoversPuncture Z) :
    ∃ f : Fin (A.dim+1) → P, BracketSystem Z f :=
  reduce_brackets G (firstBrackets_system cover (n := A.dim+1+9) (by omega))
    (cone_quotient_trdeg G A).le (by omega)

end Ericksen.AppendixJ
