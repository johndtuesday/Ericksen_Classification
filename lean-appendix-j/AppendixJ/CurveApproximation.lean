import AppendixJ.CommonPivot

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K I : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {O : I → Subring K} (U : ∀ i, ResidueCoordinate (O i))

theorem simultaneous_cutoff [Fintype I] (f : I → ℕ → Prop)
    (h : ∀ i, ∃ m : ℕ, ∀ n ≥ m, f i n) : ∃ n > 0, ∀ i, f i n := by
  choose m hm using h
  exact ⟨Finset.univ.sup m + 1,Nat.succ_pos _,fun i => hm i _
    ((Finset.le_sup (f := m) (Finset.mem_univ i)).trans (Nat.le_succ _))⟩

/-- Replace a separator e by e^n/(e^n+(1-e)^n) so it agrees with
the requested indicator function to any required finite order. -/
theorem isolate_pole [Fintype I] [DecidableEq I] (i : I) (e a : K)
    (val : ∀ j, (U j).AtValue e (if j = i then 1 else 0)) :
    ∃ b : K, ∀ j, (if j = i then a else 0) - b ∈ O j := by
  let z := fun j => if j = i then 1-e else e
  obtain ⟨n,pos,h⟩ := simultaneous_cutoff (fun j m => z j ^ m * a ∈ O j) (fun j => by
    apply (U j).absorb
    by_cases eq : j = i
    · subst j
      simpa [z] using (U i).at_one.sub (val i)
    · simpa [z,eq] using val j)
  let d := e^n + (1-e)^n
  have hd (j) : (U j).AtValue d 1 := by
    have v := ((val j).pow n).add (((U j).at_one.sub (val j)).pow n)
    by_cases eq : j = i <;> simpa [eq,zero_pow pos.ne',d] using v
  refine ⟨e^n * a / d,fun j => ?_⟩
  have inv := ((hd j).inv one_ne_zero).mem
  have nz := (hd j).nonzero one_ne_zero
  have mem := (O j).mul_mem (h j) inv
  by_cases eq : j = i
  · rw [if_pos eq]
    have b : a - e^n * a / d = z j ^ n * a * d⁻¹ := by
      rw [← div_eq_mul_inv,sub_div' nz]
      unfold d z
      rw [if_pos eq]
      ring
    rwa [b]
  · rw [if_neg eq,zero_sub,div_eq_mul_inv]
    apply (O j).neg_mem
    simpa [z,eq] using mem

variable (G : GenericSlice K Z)
  (C : ∀ y : ProjectiveReading Z, ResidueCoordinate (G.ring y.q y.x))

theorem GenericSlice.indicator (S : Finset (ProjectiveReading Z)) (x : ProjectiveReading Z)
    (hx : x ∈ S) (T : Finset (ProjectiveReading Z)) (sub : T ⊆ S) :
    ∃ e : K, (∀ z ∈ S, e ∈ G.ring z.q z.x) ∧ (C x).AtValue e 1 ∧
      ∀ z ∈ T, z ≠ x → (C z).AtValue e 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,fun _ _ => Subring.one_mem _,(C x).at_one,by simp⟩
  | insert y T _ ih =>
    obtain ⟨e,r,v,h⟩ := ih (Finset.subset_insert _ _ |>.trans sub)
    by_cases eq : x = y
    · subst y
      exact ⟨e,r,v,fun z hz ne => h z ((Finset.mem_insert.mp hz).resolve_left ne) ne⟩
    obtain ⟨a,ra,vx,vy⟩ := G.separate_pair C S x y hx (sub (Finset.mem_insert_self _ _)) eq
    refine ⟨e*a,fun z hz => Subring.mul_mem _ (r z hz) (ra z hz),by simpa using v.mul vx,?_⟩
    intro z hz ne
    rcases Finset.mem_insert.mp hz with rfl|hz
    · have m := r z (sub (Finset.mem_insert_self _ _))
      have u : (C z).AtValue e ((C z).val ⟨_,m⟩) := ⟨m,rfl⟩
      simpa using u.mul vy
    · have m := ra z (sub (Finset.mem_insert_of_mem hz))
      have u : (C z).AtValue a ((C z).val ⟨_,m⟩) := ⟨m,rfl⟩
      simpa using (h z hz ne).mul u

include C in
/-- A rational function matching finitely many prescribed principal
parts at distinct projective readings. Other poles are allowed. -/
theorem GenericSlice.approximate (S : Finset (ProjectiveReading Z)) (v : ↥S → K) :
    ∃ a : K, ∀ i : ↥S, v i - a ∈ G.ring i.val.q i.val.x := by
  classical
  have step (i : ↥S) : ∃ b : K, ∀ j : ↥S,
      (if j = i then v i else 0) - b ∈ G.ring j.val.q j.val.x := by
    obtain ⟨e,_,h,t⟩ := G.indicator C S i i.property S (Finset.Subset.refl _)
    apply isolate_pole (fun j : ↥S => C j.val) i e
    intro j
    split_ifs with eq
    · subst j; exact h
    · exact t _ j.property (fun z => eq (Subtype.ext z))
  choose b hb using step
  refine ⟨∑ i, b i,fun j => ?_⟩
  have h : ∑ i : ↥S, ((if j = i then v i else 0) - b i) ∈ G.ring j.val.q j.val.x :=
    Subring.sum_mem _ fun i _ => hb i j
  simpa [Finset.sum_sub_distrib] using h

end Ericksen.AppendixJ
