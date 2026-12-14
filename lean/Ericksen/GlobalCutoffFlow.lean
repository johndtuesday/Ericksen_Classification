import Ericksen.CompactFieldCutoff
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {V : E → E}

/-- Picard's theorem on a symmetric interval of any prescribed finite
radius. The ball in state space grows with the time interval. -/
theorem cutoff_interval_solution (W : CompactFieldCutoff K V) (x : E)
    (T : ℝ) (hT : 0 < T) : ∃ f : ℝ → E, f 0 = x ∧
    ∀ t ∈ Ioo (-T) T, HasDerivAt f (W.field (f t)) t := by
  have data : IsPicardLindelof (fun _ => W.field) (-T) 0 T x W.rate (W.speed*T) W.speed :=
    ⟨⟨by linarith, hT.le⟩, by positivity, fun _ _ => W.lipschitz.lipschitzOnWith,
      fun _ _ => continuousOn_const, fun _ _ z _ => W.bound z, by simp⟩
  obtain ⟨f,base,eq⟩ := data.exists_forall_hasDerivWithinAt_Icc_eq x
  exact ⟨f,base,fun t ht => (eq t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- The chosen finite-interval solutions agree throughout the overlap.
This permits a single all-time trajectory for each initial state. -/
theorem cutoff_complete_solution (W : CompactFieldCutoff K V) (x : E) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (W.field (f t)) t := by
  let T (t : ℝ) := |t|+1
  have pos (t) : 0 < T t := by dsimp [T]; positivity
  have mem (t) : t ∈ Ioo (-T t) (T t) := by
    dsimp [T]; constructor <;> linarith [le_abs_self t,neg_abs_le t]
  let g (t : ℝ) := (cutoff_interval_solution W x (T t) (pos t)).choose
  have spec (t) := (cutoff_interval_solution W x (T t) (pos t)).choose_spec
  let f (t : ℝ) := g t t
  have agree (a t : ℝ) (ht : t ∈ Ioo (-T a) (T a)) : f t = g a t := by
    let R := min (T a) (T t)
    have hR : 0 < R := lt_min (pos _) (pos _)
    have sub (s) (hs : s ∈ Ioo (-R) R) : s ∈ Ioo (-T a) (T a) ∧ s ∈ Ioo (-T t) (T t) := by
      rcases hs with ⟨lo,hi⟩
      exact ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) lo,hi.trans_le (min_le_left _ _)⟩,
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) lo,hi.trans_le (min_le_right _ _)⟩⟩
    have same := ODE_solution_unique_of_mem_Ioo (v := fun _ => W.field) (s := fun _ => univ)
      (fun _ _ => W.lipschitz.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-R) R from ⟨neg_lt_zero.mpr hR,hR⟩)
      (fun s hs => ⟨(spec t).2 s (sub s hs).2,mem_univ _⟩)
      (fun s hs => ⟨(spec a).2 s (sub s hs).1,mem_univ _⟩) ((spec t).1.trans (spec a).1.symm)
    exact same ⟨by apply neg_lt.mpr; exact lt_min (neg_lt.mp ht.1) (neg_lt.mp (mem t).1),
      lt_min ht.2 (mem t).2⟩
  refine ⟨f,(spec 0).1,?_⟩
  intro t
  have germ : f =ᶠ[𝓝 t] g t := Filter.mem_of_superset (Ioo_mem_nhds (mem t).1 (mem t).2) (fun s hs => agree t s hs)
  exact ((spec t).2 t (mem t)).congr_of_eventuallyEq germ

/-- A globally defined flow chosen from the complete Picard solutions. -/
def cutoffFlow (W : CompactFieldCutoff K V) (p : ℝ × E) : E :=
  (cutoff_complete_solution W p.2).choose p.1

theorem cutoff_flow_zero (W : CompactFieldCutoff K V) (x : E) : cutoffFlow W (0,x) = x :=
  (cutoff_complete_solution W x).choose_spec.1

theorem cutoff_flow_time_derivative (W : CompactFieldCutoff K V) (t : ℝ) (x : E) :
    HasDerivAt (fun s => cutoffFlow W (s,x)) (W.field (cutoffFlow W (t,x))) t :=
  (cutoff_complete_solution W x).choose_spec.2 t

end
end Ericksen.Plane
