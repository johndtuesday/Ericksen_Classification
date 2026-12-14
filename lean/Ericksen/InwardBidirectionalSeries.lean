import Ericksen.InwardScalarCoefficients

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Reading a mixed Taylor array first in its radial and then its transverse variable. -/
structure InwardSlices (X : ℝ×ℝ → E) (u : ℕ → ℕ → E) : Prop where
  outer : ∀ᶠ s in 𝓝 (0:ℝ), InwardPower (fun r => X (r,s)) (fun n => inwardScaledRow u n s)
  inner : ∀ n, InwardPower (inwardScaledRow u n) (u n)

/-- A product-neighborhood identity gives radial germ identities for every sufficiently small label. -/
theorem inward_slice_eventually {P : ℝ×ℝ → Prop} (h : ∀ᶠ q in 𝓝 0,P q) :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ᶠ r in 𝓝 (0:ℝ),P (r,s) := by
  have sw : Tendsto (Prod.swap : ℝ×ℝ → ℝ×ℝ) (𝓝 0) (𝓝 0) := continuous_swap.continuousAt
  have e := sw.eventually h
  rw [show (0:ℝ×ℝ)=(0,0) from rfl,nhds_prod_eq] at e
  exact e.curry

/-- The geometric majorant gives absolute joint summability throughout a real bidisk. -/
theorem inward_absolute_bidisk {u : ℕ → ℕ → E} {C L : ℝ} (hl : 0<L)
    (bd : ∀ n k,‖u n k‖≤C*L^n*L^k) {r s : ℝ} (hr : ‖r‖*L<1) (hs : ‖s‖*L<1) :
    Summable (fun i : ℕ×ℕ => r^i.1 • s^i.2 • u i.1 i.2) := by
  have a := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg r) hl.le) hr
  have b := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg s) hl.le) hs
  have prod := a.mul_of_nonneg b (fun _ => by positivity) (fun _ => by positivity)
  apply Summable.of_norm_bounded (g:=fun i : ℕ×ℕ => C*((‖r‖*L)^i.1*(‖s‖*L)^i.2)) (prod.mul_left C)
  intro i
  simp only [norm_smul,norm_pow]
  calc
    _ ≤ ‖r‖^i.1*(‖s‖^i.2*(C*L^i.1*L^i.2)) := by gcongr; exact bd _ _
    _ = _ := by simp only [mul_pow]; ring

/-- Absolute summability permits reading the same scaled sum in the other variable first. -/
theorem inward_reverse_sum {u : ℕ → ℕ → E} {r s : ℝ} {x : E}
    (hs : Summable (fun i : ℕ×ℕ => r^i.1 • s^i.2 • u i.1 i.2))
    (h : HasSum (fun n => r^n • inwardScaledRow u n s) x) :
    HasSum (fun k => s^k • inwardScaledRow (fun k n => u n k) k r) x := by
  let F := fun i : ℕ×ℕ => r^i.1 • s^i.2 • u i.1 i.2
  have sum : Summable F := hs
  have first := sum.hasSum.prod_fiberwise (fun n => (sum.prod_factor n).hasSum)
  have val : ∑' i,F i=x := first.unique (by simpa only [F,inwardScaledRow,tsum_const_smul''] using h)
  have other := sum.prod_symm.hasSum.prod_fiberwise fun k => (sum.prod_symm.prod_factor k).hasSum
  have ev : (∑' i : ℕ×ℕ,F i.swap)=x := ((Equiv.prodComm ℕ ℕ).tsum_eq F).trans val
  rw [ev] at other
  convert other using 1
  funext k
  change s^k • (∑' n,r^n • u n k) = ∑' n,r^n • s^k • u n k
  simp only [smul_comm (r^_) (s^k),tsum_const_smul'']

set_option maxHeartbeats 650000 in
/-- The genuine Taylor coefficients can be read in either coordinate order, including
on both axes. Absolute summability justifies interchanging the two infinite sums. -/
theorem inward_bidirectional_slices {X : ℝ×ℝ → E} {p : FormalMultilinearSeries ℝ (ℝ×ℝ) E}
    (hp : HasFPowerSeriesAt X p 0) :
    InwardSlices X (inwardCoefficient p) ∧
      InwardSlices (fun q => X q.swap) (fun k n => inwardCoefficient p n k) := by
  let u := inwardCoefficient p
  obtain ⟨C,L,hc,hl,bd⟩ := inward_coefficient_majorant p hp.radius_pos
  have sm : ∀ᶠ t : ℝ in 𝓝 0,‖t‖*L<1 := by
    have h := ((continuous_norm.mul (continuous_const (y:=L))).continuousAt (x:=(0:ℝ))).tendsto
    exact h.eventually (gt_mem_nhds (show ‖(0:ℝ)‖*L<1 by simp))
  have flip : ∀ᶠ q : ℝ×ℝ in 𝓝 0, HasSum (fun k => q.2^k • inwardScaledRow (fun k n => u n k) k q.1) (X q) := by
    filter_upwards [inward_joint_expansion hp, (continuous_fst.continuousAt (x:=(0:ℝ×ℝ))).tendsto.eventually sm,
      (continuous_snd.continuousAt (x:=(0:ℝ×ℝ))).tendsto.eventually sm] with q h hr hs
    exact inward_reverse_sum (inward_absolute_bidisk hl bd hr hs) h
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact inward_slice_eventually (P:=fun q => HasSum (fun n : ℕ => q.1^n • inwardScaledRow u n q.2) (X q)) (inward_joint_expansion hp)
  · intro n
    exact inward_power_iff.mpr (inward_label_row_power p hp.radius_pos n)
  · rw [show (0:ℝ×ℝ)=(0,0) from rfl,nhds_prod_eq] at flip
    exact flip.curry
  · intro k
    filter_upwards [sm] with r hr
    apply Summable.hasSum
    have a := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg r) hl.le) hr
    apply Summable.of_norm_bounded (g:=fun n => (‖r‖*L)^n*(C*L^k)) (a.mul_right _)
    intro n
    simp only [norm_smul,norm_pow]
    calc
      _ ≤ ‖r‖^n*(C*L^n*L^k) := by gcongr; exact bd _ _
      _ = _ := by rw [mul_pow]; ring

end
end Ericksen.Plane.CylinderModes
