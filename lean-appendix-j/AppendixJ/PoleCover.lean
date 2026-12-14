import AppendixJ.UniformPoleBound

set_option maxHeartbeats 1700000
namespace Ericksen.AppendixJ
variable {Y K : Type} [Field K] [Algebra ℂ K] {O : Y → Subring K}
  (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) (h : K)
  (inside : ∀ y ∈ S, h ∉ O y) (away : ∀ y ∉ S, h ∈ O y) (nz : h ≠ 0)
include inside away nz

/-- Strip one power of the common polar function at a time.
Crucially, the bound n does not grow with the pole order m. -/
theorem lift_principal_parts (n : ℕ) (band : ∀ x : (i : ↥S) → (U i.val).space, ∃ b : K,
    (∀ y ∉ S, h^n * b ∈ O y) ∧ ∀ i : ↥S, h * ((x i : K) - b) ∈ O i.val)
    (v : ↥S → K) :
    ∃ b : K, (∀ y ∉ S, h^n * b ∈ O y) ∧ ∀ i : ↥S, v i - b ∈ O i.val := by
  obtain ⟨m,pos,reg⟩ := simultaneous_cutoff (fun i : ↥S => fun m => h⁻¹^m * v i ∈ O i.val)
    (fun i => (U i.val).absorb ((U i.val).pole_inverse (inside _ i.property)) _)
  clear pos
  induction m generalizing v with
  | zero =>
    exact ⟨0,fun y _ => by rw [mul_zero]; exact (O y).zero_mem,fun i => by simpa using reg i⟩
  | succ m ih =>
    obtain ⟨c,hc,rc⟩ := ih (fun i => h⁻¹ * v i) (fun i => by
      rw [← mul_assoc,← pow_succ]; exact reg i)
    obtain ⟨b,hb,rb⟩ := band (fun i => ⟨_,rc i⟩)
    refine ⟨h*(c+b),fun y hy => ?_,fun i => ?_⟩
    · rw [mul_left_comm,mul_add (h^n)]
      exact (O y).mul_mem (away y hy) ((O y).add_mem (hc y hy) (hb y hy))
    · have e : v i - h*(c+b) = h*((h⁻¹ * v i-c)-b) := by
        rw [sub_sub,mul_sub,mul_inv_cancel_left₀ nz]
      rw [e]
      exact rb i

theorem pole_cover (poles : ∀ a : K, {y | a ∉ O y}.Finite)
    (approx : ∀ v : ↥S → K, ∃ a : K, ∀ i : ↥S, v i - a ∈ O i.val) :
    ∃ n, ∀ v, ∃ x, v - regularInclusion (selectedCoordinates U S) x ∈ shiftedSpace U S h n := by
  obtain ⟨n,band⟩ := uniform_pole_bound U S h inside away nz poles approx
  refine ⟨n,fun v => ?_⟩
  obtain ⟨b,p,e⟩ := lift_principal_parts U S h inside away nz n band v
  exact ⟨fun i => ⟨_,e i⟩,b,p,fun i => sub_sub_cancel _ _⟩

end Ericksen.AppendixJ
