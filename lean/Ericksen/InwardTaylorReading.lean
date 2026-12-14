import Ericksen.InwardPhysicalTrace

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Finset
open scoped NNReal ENNReal
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A single row of vector coefficients viewed as an ordinary one-variable power series. -/
def inwardLabelSeries (u : ℕ → ℕ → D) (n : ℕ) : FormalMultilinearSeries ℝ ℝ D :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (u n k)

omit [CompleteSpace D] in
theorem inward_label_row_sum (u : ℕ → ℕ → D) (n : ℕ) :
    (inwardLabelSeries u n).sum=inwardScaledRow u n := by
  funext s
  simp only [FormalMultilinearSeries.sum,inwardLabelSeries,inwardScaledRow,ContinuousMultilinearMap.mkPiRing_apply,Fin.prod_const]

/-- Every true row represents an analytic germ of the scaled axial variable. -/
theorem inward_label_row_power (p : FormalMultilinearSeries ℝ (ℝ×ℝ) D) (rp : 0<p.radius) (n : ℕ) :
    HasFPowerSeriesAt (inwardScaledRow (inwardCoefficient p) n) (inwardLabelSeries (inwardCoefficient p) n) 0 := by
  obtain ⟨C,L,hc,hl,bound⟩ := inward_coefficient_majorant p rp
  let v : ℝ≥0 := ⟨L⁻¹,by positivity⟩
  have vp : 0<(v:ℝ≥0∞) := by exact_mod_cast (show 0<(v:ℝ) by dsimp [v]; positivity)
  have rad : 0<(inwardLabelSeries (inwardCoefficient p) n).radius := vp.trans_le
    ((inwardLabelSeries (inwardCoefficient p) n).le_radius_of_bound (C*L^n) (r:=v) (by
      intro k
      simp only [inwardLabelSeries,ContinuousMultilinearMap.norm_mkPiRing]
      calc
        _ ≤ C*L^n*L^k*(L⁻¹)^k := mul_le_mul_of_nonneg_right (bound n k) (by positivity)
        _ = _ := by rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hl.ne'),mul_one]))
  rw [←inward_label_row_sum]
  exact ((inwardLabelSeries (inwardCoefficient p) n).hasFPowerSeriesOnBall rad).hasFPowerSeriesAt

/-- Constancy of the zero-radius edge at zero forces the entire zeroth row
of its genuine bivariate coefficients to vanish. -/
theorem inward_edge_coefficients {X : ℝ×ℝ → D} {p : FormalMultilinearSeries ℝ (ℝ×ℝ) D}
    (hp : HasFPowerSeriesAt X p 0) (edge : ∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0) : ∀ k,inwardCoefficient p 0 k=0 := by
  have pull : Tendsto (fun s : ℝ => ((0,s):ℝ×ℝ)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : inwardScaledRow (inwardCoefficient p) 0 =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [pull.eventually (inward_joint_expansion hp),edge] with s sum at0
    have vanish : HasSum (fun n : ℕ => (0:ℝ)^n • inwardScaledRow (inwardCoefficient p) n s)
        (inwardScaledRow (inwardCoefficient p) 0 s) := by
      simpa [zero_pow_eq] using (hasSum_single (β:=ℕ) 0 (fun n h => show (0:ℝ)^n • inwardScaledRow (inwardCoefficient p) n s=0 by
        rw [zero_pow h,zero_smul]))
    exact (vanish.unique sum).trans at0
  have base := (inward_label_row_power p hp.radius_pos 0).eq_zero_of_eventually eq
  intro k
  have got := congrArg (fun q : FormalMultilinearSeries ℝ ℝ D => q k fun _ => (1:ℝ)) base
  simpa [inwardLabelSeries] using got

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- A common positive sector, in particular one obtained from the physical seed, supplies
the iterated-series germ used by the fixed-width theorem. -/
theorem scaled_reading_of_joint_taylor {X : ℝ×ℝ → D} {z : ℝ → ℝ → E} {H : D → E} {j : ℝ}
    {p : FormalMultilinearSeries ℝ (ℝ×ℝ) D} (hp : HasFPowerSeriesAt X p 0)
    (src : (H ∘ X) =ᶠ[𝓝[positiveScaledSector] 0] fun q => z (j+q.1*q.2) q.1) :
    ScaledInwardReading z j H (inwardCoefficient p) := by
  have both := (inward_joint_expansion hp).and (eventually_nhdsWithin_iff.mp src)
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp both
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds dp)] with r pos small
  filter_upwards [ball_mem_nhds (0:ℝ) dp] with s hs
  have box : (r,s)∈ball (0:ℝ×ℝ) δ := by
    change max (dist r 0) (dist s 0)<δ
    apply max_lt _ hs
    simpa only [Real.dist_eq,sub_zero,abs_of_pos (show 0<r from pos)] using small
  exact ⟨X (r,s),(inside box).1,((inside box).2 pos).symm⟩

/-- The coefficient comparison that remains between the two free analytic field
identities and their Taylor recurrences. The zeroth row is proved separately. -/
def InwardCoefficientComparison (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] : Prop :=
  ∀ (X : ℝ×ℝ → D) (R Z : D → D) (p : FormalMultilinearSeries ℝ (ℝ×ℝ) D)
    (a b : FormalMultilinearSeries ℝ D D),HasFPowerSeriesAt X p 0 →
    HasFPowerSeriesAt R a 0 → HasFPowerSeriesAt Z b 0 → R 0=0 → Z 0=0 →
    (∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0) →
    (∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=R (X q) ∧ fderiv ℝ X q (0,1)=Z (X q)) →
    let u := inwardCoefficient p
    (∀ n,0<n → fderiv ℝ R 0 (u n n)+inwardNonlinearCoeff a u n n=0) ∧
      ∀ n,0<n → ∀ k,n≤k → ((k+1:ℕ):ℝ) • u n (k+1)=fderiv ℝ Z 0 (u n k)+inwardNonlinearCoeff b u n k

end
end Ericksen.Plane.CylinderModes
