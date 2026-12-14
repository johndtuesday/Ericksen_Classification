import Ericksen.InteriorEstimate

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- A translated open ball for the five-dimensional Euclidean length. -/
def ellipticBall (c : Space) (R : ℝ) : Set Space := {x | fiveLength (x-c) < R}

private def euclideanCoords (p : Space) : EuclideanSpace ℝ (Fin 5) :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm (Fin.cons p.2 p.1)

private theorem norm_coords (p : Space) : ‖euclideanCoords p‖ = fiveLength p := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  simp [euclideanCoords, fiveLength, radius, Fin.sum_univ_succ (n := 4), Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (p.1 i))), add_comm]

theorem fiveLength_triangle (p q : Space) : fiveLength (p+q) ≤ fiveLength p + fiveLength q := by
  have eq : euclideanCoords (p+q) = euclideanCoords p + euclideanCoords q := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simpa only [← norm_coords,eq] using (norm_add_le (euclideanCoords p) (euclideanCoords q))

theorem fiveLength_sub_comm (p q : Space) : fiveLength (p-q) = fiveLength (q-p) := by
  have eq : euclideanCoords (p-q) = -euclideanCoords (q-p) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change p.2-q.2 = -(q.2-p.2)
      ring
    · change p.1 j - q.1 j = -(q.1 j-p.1 j)
      ring
  rw [←norm_coords,eq,norm_neg,norm_coords]

theorem fiveLength_eq_zero {p : Space} : fiveLength p = 0 ↔ p = 0 := by
  rw [←norm_coords,norm_eq_zero]
  constructor
  · intro h
    apply Prod.ext
    · funext i
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 5) => w i.succ) h
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 5) => w 0) h
  · rintro rfl
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem mem_fiveBall_iff_length {x : Space} {R : ℝ} (hR : 0 < R) :
    x ∈ fiveBall R ↔ fiveLength x < R := by
  exact (Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hR.le).symm

private theorem ellipticBall_open (c : Space) (R : ℝ) : IsOpen (ellipticBall c R) := by
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

/-- Essential interval bounds on an open Euclidean ball hold at every
continuity point of the specified representative in that ball. -/
theorem interval_at_continuity {u : Space → ℝ} {c p : Space} {R a b : ℝ}
    (h : ∀ᵐ x : Space, x ∈ ellipticBall c R → u x ∈ Icc a b)
    (hp : p ∈ ellipticBall c R) (hu : ContinuousAt u p) : u p ∈ Icc a b := by
  by_contra bad
  have ev := hu ((isClosed_Icc.isOpen_compl).mem_nhds bad)
  have near : {x : Space | x ∈ ellipticBall c R ∧ u x ∈ (Icc a b)ᶜ} ∈ 𝓝 p := inter_mem ((ellipticBall_open c R).mem_nhds hp) ev
  have pos := Measure.measure_pos_of_mem_nhds (volume : Measure Space) near
  have zero : volume {x : Space | x ∈ ellipticBall c R ∧ u x ∈ (Icc a b)ᶜ} = 0 := by
    have sets : {x : Space | x ∈ ellipticBall c R ∧ u x ∈ (Icc a b)ᶜ} =
        {x | ¬(x ∈ ellipticBall c R → u x ∈ Icc a b)} := by ext x; simp [Classical.not_imp]
    rw [sets]
    exact ae_iff.mp h
  exact pos.ne' zero

end
end Ericksen.Plane.RadialLift
