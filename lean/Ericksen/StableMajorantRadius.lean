import Ericksen.NormalCompositionMass

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive radius for the field controls all nonlinear partial sums by a single quadratic.
The field coefficient norms need no sign or cancellation information. -/
theorem nonlinear_field_mass (g : FormalMultilinearSeries ℝ E E) (rad : 0<g.radius) :
    ∃ δ B : ℝ, 0<δ ∧ 0≤B ∧ ∀ t,0≤t → t≤δ → ∀ N : ℕ,
      ∑ k ∈ Finset.Ico 2 N, ‖g k‖*t^k ≤ B*t^2 := by
  obtain ⟨d,hd,small⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp rad
  have pos : 0<(d:ℝ) := by exact_mod_cast hd
  let M := ∑' n,‖g n‖*(d:ℝ)^n
  have Mpos : 0≤M := tsum_nonneg fun _ => by positivity
  refine ⟨d,M/(d:ℝ)^2,pos,by positivity,?_⟩
  intro t ht le N
  have ratio : 0≤t^2/(d:ℝ)^2 := by positivity
  calc
    _ ≤ ∑ k ∈ Finset.Ico 2 N, ‖g k‖*(d:ℝ)^k*(t^2/(d:ℝ)^2) := by
      apply Finset.sum_le_sum; intro k hk
      have eq : k=(k-2)+2 := by have := (Finset.mem_Ico.mp hk).1; omega
      conv_lhs => rhs; rw [eq,pow_add]
      conv_rhs => lhs; rhs; rw [eq,pow_add]
      rw [show ‖g k‖*((d:ℝ)^(k-2)*d^2)*(t^2/(d:ℝ)^2)=‖g k‖*((d:ℝ)^(k-2)*t^2) by field_simp; ring]
      gcongr
    _ ≤ M*(t^2/(d:ℝ)^2) := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((g.summable_norm_mul_pow small).sum_le_tsum _ (fun _ _ => by positivity)) ratio
    _ = _ := by ring

/-- Uniform estimate for the weighted mass of a finite solution of the coefficient recurrence. -/
theorem normal_mass_step {a b : ℕ → ℝ} (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    {C D₀ r : ℝ} (hc : 0≤C) (hd : 0≤D₀) (hr : 0≤r) {N : ℕ} (hi : 2≤N)
    (step : ∀ n,3≤n → a n≤C*nonlinearMass b a n+D₀*a (n-1)) :
    let w := fun n => a n*r^n
    ∑ n ∈ Finset.range (N+1),w n ≤ ∑ n ∈ Finset.range 3,w n +
      C*(∑ k ∈ Finset.Ico 2 (N+1),b k*(∑ n ∈ Finset.Ico 1 N,w n)^k) + D₀*r*∑ n ∈ Finset.range N,w n := by
  intro w
  have wn (n : ℕ) : 0≤w n := mul_nonneg (ha _) (pow_nonneg hr _)
  have bound (n : ℕ) (hn : 3≤n) : w n≤C*nonlinearMass b w n+(D₀*r)*w (n-1) := by
    have eq : r^n=r^(n-1)*r := by rw [←pow_succ]; congr 1; omega
    calc
      _ ≤ (C*nonlinearMass b a n+D₀*a (n-1))*r^n := mul_le_mul_of_nonneg_right (step n hn) (pow_nonneg hr _)
      _ = _ := by dsimp [w]; rw [nonlinearMass_scale,add_mul,eq]; ring
  have outer := nonlinearMass_partial wn hb N
  have inner : ∑ n ∈ Finset.Ico 3 (N+1), w (n-1)≤∑ n ∈ Finset.range N,w n := by
    rw [←Finset.sum_Ico_add' (fun n => w (n-1)) 2 N 1]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => wn i)
  have ta : ∑ n ∈ Finset.Ico 3 (N+1),nonlinearMass b w n≤∑ n ∈ Finset.range (N+1),nonlinearMass b w n :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
      fun n _ _ => nonlinearMass_nonneg hb wn n
  rw [←Finset.sum_range_add_sum_Ico w (show 3≤N+1 by omega)]
  calc
    _ ≤ (∑ n ∈ Finset.range 3,w n)+∑ n ∈ Finset.Ico 3 (N+1),(C*nonlinearMass b w n+(D₀*r)*w (n-1)) :=
      add_le_add_left (Finset.sum_le_sum fun n h => bound n (Finset.mem_Ico.mp h).1) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←add_assoc]
      exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (ta.trans outer) hc) _) (mul_le_mul_of_nonneg_left inner (mul_nonneg hd hr))

set_option maxHeartbeats 1600000 in
/-- The shifted coefficient plus nonlinear composition majorant has positive radius.
The scalar radius is selected before induction on the polynomial degree. -/
theorem normal_recurrence_radius (p : FormalMultilinearSeries ℝ D E) (g : FormalMultilinearSeries ℝ E E)
    (rad : 0<g.radius) (zero : p 0=0) {C D₀ : ℝ} (hc : 0≤C) (hd : 0≤D₀)
    (step : ∀ n,3≤n → ‖p n‖≤C*nonlinearMass (fun k => ‖g k‖) (fun i => ‖p i‖) n+D₀*‖p (n-1)‖) :
    0<p.radius := by
  obtain ⟨δ,B,hδ,hB,hg⟩ := nonlinear_field_mass g rad
  let s := min δ (1/(3*(C*B+1)))
  have spos : 0<s := lt_min hδ (by positivity)
  have sb : s*(3*(C*B+1))≤1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let J := ‖p 1‖+‖p 2‖
  have hj : 0≤J := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let r := min 1 (min (1/(3*(D₀+1))) (s/(3*(J+1))))
  have hr : 0<r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have small : r≤1 := min_le_left .. 
  have dr : r*(3*(D₀+1))≤1 := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have jr : r*(3*(J+1))≤s := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  let w := fun n => ‖p n‖*r^n
  have wn n : 0≤w n := mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have first : ∑ n ∈ Finset.range 3,w n ≤ s/3 := by
    have e : r^2≤r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr small)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,w,zero,pow_zero,norm_zero,zero_mul,pow_one]
    dsimp [J] at jr
    nlinarith [mul_nonneg (norm_nonneg (p 2)) (sub_nonneg.mpr e)]
  have allN (N : ℕ) : ∑ n ∈ Finset.range N,w n≤s := by
    induction N with
    | zero => simpa using spos.le
    | succ N ih =>
      by_cases hi : 2≤N
      · have mass := normal_mass_step (fun i => norm_nonneg (p i)) (fun i => norm_nonneg (g i)) hc hd hr.le hi step
        let t := ∑ n ∈ Finset.Ico 1 N,w n
        have ts : t≤s := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2) (fun i _ _ => wn i)) ih
        have ht : 0≤t := Finset.sum_nonneg fun i _ => wn i
        have og := hg t ht (ts.trans (min_le_left ..)) (N+1)
        have cb : C*B*s≤1/3 := by nlinarith only [sb,spos]
        have dc : D₀*r≤1/3 := by nlinarith only [dr,hr]
        have term : C*(∑ k ∈ Finset.Ico 2 (N+1), ‖g k‖*t^k)≤s/3 := calc
          _ ≤ C*(B*t^2) := mul_le_mul_of_nonneg_left og hc
          _ ≤ C*(B*s^2) := by gcongr
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right cb spos.le]
        have shift : D₀*r*(∑ n ∈ Finset.range N,w n)≤s/3 :=
          (mul_le_mul_of_nonneg_left ih (mul_nonneg hd hr.le)).trans (by nlinarith only [mul_le_mul_of_nonneg_right dc spos.le])
        exact mass.trans (by change _ + C*(∑ k ∈ Finset.Ico 2 (N+1), ‖g k‖*t^k)+_ ≤ _; linarith only [first,term,shift])
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : N+1≤3)) (fun i _ _ => wn i)).trans (first.trans (by linarith))
  let ρ : NNReal := ⟨r,hr.le⟩
  have pos : (0:ENNReal)<ρ := by exact_mod_cast hr
  exact pos.trans_le (p.le_radius_of_bound s (r:=ρ) (fun n => (Finset.single_le_sum (f:=w) (fun i _ => wn i) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (allN (n+1))))
end
end Ericksen.Plane.CylinderModes
