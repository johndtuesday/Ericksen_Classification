import AppendixJ.RootChoice

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1700000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

/-- Only one chosen pair of square roots occurs in the arithmetic.
The two sets of equations must be necessary on the ordered frames
where the corresponding minor is used. -/
structure OrderedMinor (F : LabelFrame A) (s u : ℝ) where
  v : ℂ
  w : ℂ
  null : jointNullCenter s u ![1,v,w]
  p : Fin 56 → P
  ordinary : s*u ≠ 1 →
    heisenbergMinor p (heisenbergState v w) heisenbergOrdinaryRows heisenbergOrdinaryColumns ≠ 0
  progression : s*u = 1 →
    heisenbergMinor p (heisenbergState v w) heisenbergProgressionRows heisenbergProgressionColumns ≠ 0
  rows : ∀ G : LabelFrame A, G.d = F.d → G.full →
    (s*u ≠ 1 → ∀ i, p (heisenbergOrdinaryRows i) ∈ G.relations) ∧
    (s*u = 1 → ∀ i, p (heisenbergProgressionRows i) ∈ G.relations)

variable {s u : ℝ}

theorem ordered_minor_from_tables {v w : ℂ} (null : jointNullCenter s u ![1,v,w])
    (hs : 0 < s) (hs1 : s < 1) (hu : 1 < u) (p : Fin 56 → P)
    (necessary : ∀ G : LabelFrame A, G.d = F.d → G.full → ∀ i, p i ∈ G.relations)
    (c : Fin 132 → ℤ) (exps : Fin 132 → ℕ × ℕ) (q : Fin 15 → ℤ)
    (pc : ∀ i, 0 < c i) (pq : ∀ i, 0 < q i)
    (first : ∃ unit : ℂˣ,
      heisenbergMinor p (heisenbergState v w) heisenbergOrdinaryRows
        heisenbergOrdinaryColumns = unit * ((((s-1)/(u-1))*u+1 : ℝ) : ℂ) *
          (chamberValue c exps (1/s-1) (u-1) : ℝ))
    (second : s*u = 1 → ∃ unit : ℂˣ,
      heisenbergMinor p (heisenbergState v w) heisenbergProgressionRows
        heisenbergProgressionColumns = unit * (chamberValue q (fun i => (0,(i : ℕ))) 1 (u-1) : ℝ)) :
    Nonempty (OrderedMinor F s u) := by
  obtain ⟨off,on⟩ := heisenberg_minor_cover hs hs1 hu _ _ c exps q pc pq first second
  exact ⟨⟨v,w,null,p,off,on,fun G eq full =>
    ⟨fun _ _ => necessary G eq full _,fun _ _ => necessary G eq full _⟩⟩⟩

variable [IsDomain A]

theorem LabelFrame.ordered_bound (full : F.full) (T : OrderedMinor F s u)
    (hu : (u : ℂ) ≠ 1) {x y : ℂ} (null : jointNullCenter s u ![1,x,y])
    (h : F.center x y) : Algebra.trdeg ℂ A ≤ 3 := by
  obtain ⟨G,d,g,hit⟩ := F.choose_roots full h hu null T.null
  have point := G.center_point hit
  have inc : G.relations ≤ RingHom.ker (eval (heisenbergState T.v T.w)) :=
    fun _ hp => point _ hp
  letI := G.relations_prime
  rw [← (G.presentation g).trdeg_eq]
  by_cases e : s*u = 1
  · exact selected_minor_trdeg _ _ inc T.p _ _ ((T.rows G d g).2 e) (T.progression e)
  · exact selected_minor_trdeg _ _ inc T.p _ _ ((T.rows G d g).1 e) (T.ordinary e)

/-- The decreasing order in the classification is opposite to the
increasing order in the determinant replay. -/
theorem LabelFrame.decreasing_bound (full : F.full) (T : OrderedMinor (F.change true) u s)
    (hs : (s : ℂ) ≠ 1) {x y : ℂ} (null : jointNullCenter s u ![1,x,y])
    (h : F.center x y) : Algebra.trdeg ℂ A ≤ 3 := by
  obtain ⟨ny,rev⟩ := reversed_null hs null
  exact (F.change true).ordered_bound (F.change_full true full) T hs rev (F.reverse_center ny h)

end Ericksen.AppendixJ
