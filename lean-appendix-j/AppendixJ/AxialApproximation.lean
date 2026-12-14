import AppendixJ.AxialProjection
import AppendixJ.PolarArc

/-! A single direction at a time. It is enough to solve the seven
pivots modulo the requested order, with the free coordinates exact.
A full cubic graph in seven variables is unnecessary. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Polar
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

variable {s u : ℝ} {a : ℂ}
abbrev PivotGraph (s u : ℝ) (a : ℂ) := Reduction (pivots s u a) collisionSlots.free

theorem pivot_graph (c : Plus.Domain s u a) (loss : Pivot.r s u a = -1) :
    ∃ H : PivotGraph s u a, H.tangent = Pivot.tangent s u a := by
  refine reduction_of_linear _ (Pivot.centered s u a) (fun i => ?_)
  have he : pivots s u a ⊔ vars 17^2 = Plus.firstOrder s u a := by
    unfold pivots Plus.firstOrder
    exact sup_right_comm _ _ _
  rw [he,Plus.seven_exact c loss]
  exact (show Ideal.span (Set.range (fun j : Fin 17 =>
    X j - bind₁ (X ∘ collisionSlots.free) (Pivot.tangent s u a j))) ≤ Plus.graphIdeal s u a
    from le_sup_right) (Ideal.subset_span (Set.mem_range_self i))

def extend (H : PivotGraph s u a) : Graph s u a :=
  ⟨H.tangent,H.nonlinear,H.centered,H.higher,fun i => pivots_le (H.pivot i)⟩

theorem graph_eq (H : PivotGraph s u a) (k : ℕ) :
    (extend H).graph k = H.graph k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Reduction.graph,ih]; rfl

variable {m n : ℕ} {K : Ideal (Poly n)} {free : Fin m → Fin n}
  {B : Type} [CommRing B] [Algebra ℂ B] {J : Ideal B} {x : Fin n → B}

/-- The residual of the pivots is allowed to be nonzero in high order. -/
theorem precision (H : Reduction K free) (hx : ∀ i, x i ∈ J)
    (k d : ℕ) (hd : d ≤ k+1) (kill : K ≤ Ideal.comap (aeval x) (J^d)) :
    ∀ i, x i - aeval (x ∘ free) (H.graph k i) ∈ J^d := by
  induction k generalizing d with
  | zero =>
    intro i
    apply (show J^1 ≤ J^d from Ideal.pow_le_pow_right hd)
    simpa [Reduction.graph] using hx i
  | succ k ih =>
    intro i
    cases d with
    | zero => simp
    | succ d =>
      have le : J^(d+1) ≤ J^d := Ideal.pow_le_pow_right (Nat.le_succ d)
      have close := ih d (by omega) (fun _ hp => le (kill hp))
      have gain := quadratic_gain hx (H.graph_centered (v := x ∘ free)
        (fun _ => hx _) k) close (H.higher i)
      have eq : aeval x (X i - bind₁ (X ∘ free) (H.tangent i) - H.nonlinear i)
          ∈ J^(d+1) := kill (H.pivot i)
      simp only [map_sub,aeval_X,aeval_bind₁,Function.comp_apply] at eq
      rw [H.graph_eval,← sub_sub]
      exact (show x i - aeval (x ∘ free) (H.tangent i) -
          aeval (fun j => aeval (x ∘ free) (H.graph k j)) (H.nonlinear i) =
          (x i - aeval (x ∘ free) (H.tangent i) - aeval x (H.nonlinear i)) +
          (aeval x (H.nonlinear i) -
            aeval (fun j => aeval (x ∘ free) (H.graph k j)) (H.nonlinear i)) by ring) ▸
          (J^(d+1)).add_mem eq gain

abbrev Path := Fin 17 → Polynomial ℂ
def origin := Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))

structure Approx (s u : ℝ) (a : ℂ) (d : ℕ) (y : Y) (z : Path) : Prop where
  centered : ∀ i, z i ∈ origin
  coordinates : z ∘ collisionSlots.free = fun i => Polynomial.C (y i) * Polynomial.X
  vanish : pivots s u a ≤ Ideal.comap (aeval z) (origin^d)

theorem coefficient (H : PivotGraph s u a) {d : ℕ} (hd : d ≤ 4)
    {y : Y} {z : Path} (arc : Approx s u a d y z) {p : Poly 17} (hi : p ∈ vars 17^2) :
    sample d y (bind₁ ((extend H).graph 3) p) = (aeval z p).coeff d := by
  have close := precision H arc.centered 3 d hd arc.vanish
  have g := quadratic_gain arc.centered (H.graph_centered (v := z ∘ collisionSlots.free)
    (fun _ => arc.centered _) 3) close hi
  rw [arc.coordinates] at g
  rw [graph_eq,sample,ray_bind]
  exact (low g).symm

end
end Ericksen.AppendixJ.Axial
