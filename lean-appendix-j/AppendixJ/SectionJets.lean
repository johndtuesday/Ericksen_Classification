import AppendixJ.SectionApproximation

namespace Ericksen.AppendixJ.Section
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {n m d : ℕ} {K : Ideal (Poly n)} {free : Fin m → Fin n} (G : Reduction K free)
  {B : Type*} [CommRing B] [Algebra ℂ B] {J : Ideal B} {x : Fin n → B}

/-- Cancel constant and linear terms in the ambient ideal. Substitute
the graph through order k, retaining all terms through order k+1.
The ideal allows polynomial multiples, in particular linear multiples
of the conic when a cubic is reduced. -/
def Reduction.jet (G : Reduction K free) (k : ℕ) : Ideal (Poly m) :=
  (K ⊓ vars n ^ 2).map (bind₁ (G.graph k)) ⊔ vars m ^ (k+1+1)

theorem Reduction.generator (k : ℕ) {p : Poly n} (eq : p ∈ K) (high : p ∈ vars n^2) :
    bind₁ (G.graph k) p ∈ G.jet k :=
  (show _ ≤ G.jet k from le_sup_left) (Ideal.mem_map_of_mem _ (show p ∈ K ⊓ vars n^2 from ⟨eq,high⟩))

theorem Reduction.discard (k : ℕ) {p q : Poly m} (hp : p ∈ G.jet k)
    (diff : p - q ∈ vars m ^ (k+1+1)) : q ∈ G.jet k := by
  have h := (G.jet k).sub_mem hp ((show vars m ^ (k+1+1) ≤ G.jet k from le_sup_right) diff)
  simpa using h

theorem Reduction.combination (k : ℕ) {ι : Type*} (indices : Finset ι)
    (p : ι → Poly n) (coeff : ι → Poly m) (eq : ∀ i ∈ indices, p i ∈ K)
    (high : ∀ i ∈ indices, p i ∈ vars n^2) {q : Poly m}
    (cancel : (∑ i ∈ indices, coeff i * bind₁ (G.graph k) (p i)) - q ∈ vars m ^ (k+1+1)) :
    q ∈ G.jet k := by
  refine G.discard k ?_ cancel
  exact (G.jet k).sum_mem fun i hi =>
    (G.jet k).mul_mem_left _ (G.generator k (eq i hi) (high i hi))

theorem Reduction.transfer (hx : ∀ i, x i ∈ J) (kill : K ≤ RingHom.ker (aeval x)) (k : ℕ) :
    (G.jet k).map (aeval (x ∘ free)) ≤ J^(k+1+1) := by
  rw [jet,Ideal.map_sup,Ideal.map_pow]
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_)
    (pow_le_pow_left' (centered_map (fun i => hx (free i))) _)
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  change aeval (x ∘ free) (bind₁ (G.graph k) p) ∈ J^(k+1+1)
  rw [aeval_bind₁]
  have est := quadratic_gain hx (G.graph_centered (v := x ∘ free) (fun i => hx _) k)
    (G.precision hx kill k) hp.2
  rw [RingHom.mem_ker.mp (kill hp.1),zero_sub] at est
  exact (J^(k+1+1)).neg_mem_iff.mp est

theorem Reduction.evaluate (hx : ∀ i, x i ∈ J) (kill : K ≤ RingHom.ker (aeval x))
    {k : ℕ} {p : Poly m} (hp : p ∈ G.jet k) :
    aeval (x ∘ free) p ∈ J^(k+1+1) :=
  G.transfer hx kill k (Ideal.mem_map_of_mem _ hp)

theorem Reduction.error (hx : ∀ i, x i ∈ J) (kill : K ≤ RingHom.ker (aeval x))
    {M : Ideal B} (center : J ≤ M) {k : ℕ} {p : Poly m} (hp : p ∈ G.jet k) :
    aeval (x ∘ free) p ∈ M * J^(k+1) := by
  have le : J^(k+1+1) ≤ M * J^(k+1) := by
    rw [pow_succ']; exact mul_le_mul' center le_rfl
  exact le (G.evaluate hx kill hp)

include G in
/-- The first-order pivot estimate follows from the same equations. -/
theorem Reduction.linear (hx : ∀ i, x i ∈ J) (kill : K ≤ RingHom.ker (aeval x))
    {M : Ideal B} (center : J ≤ M) (i : Fin n) :
    x i ∈ Ideal.span (Set.range (x ∘ free)) ⊔ M * J := by
  have a := centered_eval (x := x ∘ free) (J := Ideal.span (Set.range (x ∘ free)))
    (fun j => Ideal.subset_span (Set.mem_range_self j)) (G.centered i)
  have b : aeval x (G.nonlinear i) ∈ M * J := by
    have le : J^2 ≤ M * J := by rw [pow_two]; exact mul_le_mul' center le_rfl
    exact le (order_eval hx (G.higher i))
  exact Submodule.mem_sup.mpr ⟨_,a,_,b,(G.pivot_eq kill i).symm⟩

end
end Ericksen.AppendixJ.Section
