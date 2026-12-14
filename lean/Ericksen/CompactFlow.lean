import Ericksen.WeightedStates
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform time, displacement, and dependence on the initial value in a bounded ball.
The ambient curves are only asserted to solve the ODE on the indicated interval. -/
structure BoundedFlow (F : E → E) (R : ℝ) where
  time : ℝ
  time_pos : 0<time
  speed : ℝ
  speed_pos : 0<speed
  stability : ℝ
  stability_pos : 0<stability
  path : E → ℝ → E
  start : ∀ a, ‖a‖≤R → path a 0=a
  equation : ∀ a, ‖a‖≤R → ∀ t∈Icc (0:ℝ) time, HasDerivAt (path a) (F (path a t)) t
  displacement : ∀ a, ‖a‖≤R → ∀ t∈Icc (0:ℝ) time, dist (path a t) a≤speed*t
  dependence : ∀ a, ‖a‖≤R → ∀ b, ‖b‖≤R → ∀ t∈Icc (0:ℝ) time,
    dist (path a t) (path b t)≤stability*dist a b

omit [FiniteDimensional ℝ E] in
private theorem confined_solution [CompleteSpace E] (F : E → E) (x : E) {T C : ℝ} (pt : 0<T) (pc : 0<C)
    {L : ℝ≥0} (data : IsPicardLindelof (fun _ => F) (-2*T) 0 (2*T) x L 1 C) :
    ∃ f : ℝ → E, f 0=x ∧ ∀ t∈Icc (0:ℝ) T, HasDerivAt f (F (f t)) t ∧ dist (f t) x≤C*t := by
  let D : PicardLindelof E := ⟨fun _ => F,-2*T,2*T,⟨0,data.ht₀⟩,x,⟨C,pc.le⟩,1,L,data⟩
  obtain ⟨f,hf⟩ := D.exists_fixed
  let g := f ∘ D.proj
  have z : g 0=x := by change f (D.proj (D.t₀:ℝ))=_; rw [D.proj_coe]; exact f.map_t₀
  refine ⟨g,z,?_⟩
  intro t ht
  have mem : t ∈ Ioo D.tMin D.tMax := by change -2*T<t ∧ t<2*T; constructor <;> linarith [ht.1,ht.2]
  let u : Icc D.tMin D.tMax := ⟨t,Ioo_subset_Icc_self mem⟩
  have eq : D.proj t=u := Subtype.ext (D.proj_of_mem u.2)
  have der := f.hasDerivWithinAt_next u
  rw [hf] at der
  have d := der.hasDerivAt (Icc_mem_nhds mem.1 mem.2)
  have h := f.lipschitz.dist_le_mul u D.t₀
  change dist (f u) (f D.t₀) ≤ C*dist t 0 at h
  rw [f.map_t₀,Real.dist_0_eq_abs,abs_of_nonneg ht.1] at h
  refine ⟨?_,?_⟩
  · change HasDerivAt (f ∘ D.proj) (F (f (D.proj t))) t
    rw [eq]; exact d
  · change dist (f (D.proj t)) x≤C*t; rwa [eq]

/-- Uniform real Picard existence and Grönwall stability, with constants independent of
the initial point in a bounded finite-dimensional ball. -/
theorem exists_bounded_flow [CompleteSpace E] (F : E → E) (reg : ContDiff ℝ 1 F) (R : ℝ) :
    Nonempty (BoundedFlow F R) := by
  let K := closedBall (0:E) (R+1)
  have compact : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A,ba⟩ := compact.exists_bound_of_continuousOn reg.continuous.continuousOn
  obtain ⟨D,bd⟩ := compact.exists_bound_of_continuousOn (reg.continuous_fderiv le_rfl).continuousOn
  let C := max A 0+1
  let L : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have pc : 0<C := by dsimp [C]; positivity
  let T := (2*C)⁻¹
  have pt : 0<T := inv_pos.mpr (by positivity)
  have fit : C*(2*T)=1 := by dsimp [T]; field_simp; ring
  have lip : LipschitzOnWith L F K := by
    apply (convex_closedBall (0:E) (R+1)).lipschitzOnWith_of_nnnorm_fderiv_le (fun _ _ => reg.differentiable le_rfl _)
    intro x hx; exact (bd x hx).trans (le_max_left _ _)
  have inside (a) (ha : ‖a‖≤R) : closedBall a 1 ⊆ K := by
    intro z hz; apply (mem_closedBall.mpr ?_)
    calc dist z 0 ≤ dist z a+dist a 0 := dist_triangle _ _ _
         _ ≤ R+1 := by rw [dist_zero_right]; linarith [mem_closedBall.mp hz]
  have sol (a) (ha : ‖a‖≤R) : ∃ f : ℝ → E, f 0=a ∧ ∀ t∈Icc (0:ℝ) T,
      HasDerivAt f (F (f t)) t ∧ dist (f t) a≤C*t := by
    apply confined_solution F a pt pc (L := L)
    refine ⟨by constructor <;> linarith,zero_le_one,fun _ _ => lip.mono (inside a ha),
      fun _ _ => continuousOn_const,fun _ _ x hx => (ba x (inside a ha hx)).trans ?_,?_⟩
    · exact (le_max_left A 0).trans (by dsimp [C]; linarith)
    · simpa [sub_zero,zero_sub] using fit.le
  let path (a : E) := if ha : ‖a‖≤R then (sol a ha).choose else fun _ => a
  have spec (a) (ha : ‖a‖≤R) : path a 0=a ∧ ∀ t∈Icc (0:ℝ) T,
      HasDerivAt (path a) (F (path a t)) t ∧ dist (path a t) a≤C*t := by
    simpa only [path,dif_pos ha] using (sol a ha).choose_spec
  have conf (a) (ha : ‖a‖≤R) (t) (ht : t ∈ Icc 0 T) : path a t ∈ K := by
    apply inside a ha; apply mem_closedBall.mpr
    have h := ((spec a ha).2 t ht).2
    nlinarith [mul_le_mul_of_nonneg_left ht.2 pc.le]
  refine ⟨⟨T,pt,C,pc,Real.exp (L*T),Real.exp_pos _,path,fun a ha => (spec a ha).1,
    fun a ha t ht => ((spec a ha).2 t ht).1,fun a ha t ht => ((spec a ha).2 t ht).2,?_⟩⟩
  intro a ha b hb t ht
  have est := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (K := L) (s := fun _ => K)
    (fun _ _ => lip)
    (fun t h => (((spec a ha).2 t h).1.continuousAt.continuousWithinAt))
    (fun t h => (((spec a ha).2 t (Ico_subset_Icc_self h)).1.hasDerivWithinAt))
    (fun t h => conf a ha t (Ico_subset_Icc_self h))
    (fun t h => (((spec b hb).2 t h).1.continuousAt.continuousWithinAt))
    (fun t h => (((spec b hb).2 t (Ico_subset_Icc_self h)).1.hasDerivWithinAt))
    (fun t h => conf b hb t (Ico_subset_Icc_self h))
    (show dist (path a 0) (path b 0)≤dist a b by rw [(spec a ha).1,(spec b hb).1]) t ht
  rw [sub_zero] at est
  rw [mul_comm (Real.exp _)]
  exact est.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.2)) dist_nonneg)

end
end Ericksen.Frame
