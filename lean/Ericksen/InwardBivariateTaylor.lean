import Ericksen.InwardSeriesDivision

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Finset
open scoped NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The genuine radial/label coefficients of a joint Banach-valued real
Taylor series, extracted by changing the center along the second coordinate. -/
def inwardCoefficient (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (n k : ℕ) : E :=
  p.changeOriginSeries n k (fun _ => (0,1)) (fun _ => (1,0))

omit [CompleteSpace E] in
theorem inward_change_origin_term (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (n k : ℕ) (r s : ℝ) :
    p.changeOriginSeries n k (fun _ => (0,s)) (fun _ => (r,0)) =
      r^n • s^k • inwardCoefficient p n k := by
  have e₁ : (0,s)=(s • ((0,1):ℝ×ℝ)) := by simp
  have e₂ : (r,0)=(r • ((1,0):ℝ×ℝ)) := by simp
  rw [e₁,e₂]
  simp only [ContinuousMultilinearMap.map_smul_univ,Fin.prod_const,ContinuousMultilinearMap.smul_apply,inwardCoefficient]

omit [CompleteSpace E] in
/-- The extracted coefficients have a geometric majorant in both indices. -/
theorem inward_coefficient_majorant (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (rp : 0<p.radius) :
    ∃ C L : ℝ,0≤C ∧ 0<L ∧ ∀ n k,‖inwardCoefficient p n k‖≤C*L^n*L^k := by
  obtain ⟨d,hd,dr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp rp
  obtain ⟨C,hc,bd⟩ := p.norm_mul_pow_le_of_lt_radius dr
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  refine ⟨C,2/d,hc.le,by positivity,?_⟩
  intro n k
  have small (m : ℕ) : ‖p m‖ ≤ C/d^m := (le_div_iff₀ (pow_pos dp _)).mpr (bd m)
  let I := {s : Finset (Fin (n+k)) // s.card=k}
  have cards : Fintype.card I ≤ 2^(n+k) := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using Fintype.card_subtype_le (fun s : Finset (Fin (n+k)) => s.card=k)
  have bound := p.nnnorm_changeOriginSeries_le_tsum n k
  rw [tsum_fintype] at bound
  have normMap : ‖p.changeOriginSeries n k‖≤(2:ℝ)^(n+k)*‖p (n+k)‖ := by
    apply le_trans (show ‖p.changeOriginSeries n k‖≤(Fintype.card I:ℝ)*‖p (n+k)‖ from by
      simpa [I,nsmul_eq_mul] using (NNReal.coe_le_coe.mpr bound))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cards) (norm_nonneg _)
  have v : ‖inwardCoefficient p n k‖ ≤ ‖p.changeOriginSeries n k‖ := by
    apply ((p.changeOriginSeries n k _).le_opNorm _).trans
    simpa [Prod.norm_def] using (p.changeOriginSeries n k).le_opNorm (fun _ => ((0,1):ℝ×ℝ))
  calc
    _ ≤ (2:ℝ)^(n+k)*(C/d^(n+k)) := v.trans (normMap.trans (mul_le_mul_of_nonneg_left (small _) (by positivity)))
    _ = _ := by simp only [div_pow,pow_add]; field_simp; ring

/-- The inner label series sums to the exact radial coefficient at the displaced center. -/
theorem inward_shifted_row (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (n : ℕ) (s : ℝ)
    (hs : ((0,s):ℝ×ℝ)∈EMetric.ball 0 p.radius) :
    inwardScaledRow (inwardCoefficient p) n s=p.changeOrigin (0,s) n (fun _ => (1,0)) := by
  have h := ContinuousMultilinearMap.hasSum_eval ((p.changeOriginSeries n).hasSum (EMetric.ball_subset_ball (p.le_changeOriginSeries_radius n) hs)) (fun _ => ((1,0):ℝ×ℝ))
  have term := fun k => inward_change_origin_term p n k 1 s
  simpa only [inwardScaledRow,term,one_pow,one_smul,FormalMultilinearSeries.changeOrigin] using h.tsum_eq

/-- Any genuine two-variable analytic germ supplies the iterated expansion on
an open product neighborhood, with radial powers outside and label powers inside. -/
theorem inward_joint_expansion {f : ℝ×ℝ → E} {p : FormalMultilinearSeries ℝ (ℝ×ℝ) E}
    (hp : HasFPowerSeriesAt f p 0) :
    ∀ᶠ q : ℝ×ℝ in 𝓝 0,HasSum (fun n : ℕ => q.1^n • inwardScaledRow (inwardCoefficient p) n q.2) (f q) := by
  obtain ⟨R,hr⟩ := hp
  let x := fun q : ℝ×ℝ => ((0,q.2):ℝ×ℝ)
  let y := fun q : ℝ×ℝ => ((q.1,0):ℝ×ℝ)
  have rate : Tendsto (fun q : ℝ×ℝ => ‖x q‖ₑ+‖y q‖ₑ) (𝓝 0) (𝓝 0) := by
    have hx : Continuous x := continuous_const.prodMk continuous_snd
    have hy : Continuous y := continuous_fst.prodMk continuous_const
    simpa [x,y] using ((continuous_enorm.comp hx).add (continuous_enorm.comp hy)).tendsto (0:ℝ×ℝ)
  filter_upwards [rate.eventually (gt_mem_nhds hr.r_pos)] with q hq
  have hx : ‖x q‖ₑ<R := (le_add_right le_rfl).trans_lt hq
  have hy : ‖y q‖ₑ<R-‖x q‖ₑ := by rw [lt_tsub_iff_right]; simpa only [add_comm] using hq
  have hs := (hr.changeOrigin hx).hasSum (mem_emetric_ball_zero_iff.mpr hy)
  have eq : 0+x q+y q=q := by ext <;> simp [x,y]
  rw [eq] at hs
  convert hs using 1
  funext n
  rw [inward_shifted_row p n q.2 (mem_emetric_ball_zero_iff.mpr (hx.trans_le hr.r_le))]
  have e : y q=q.1 • ((1,0):ℝ×ℝ) := by simp [y]
  rw [e]
  simp only [ContinuousMultilinearMap.map_smul_univ,Fin.prod_const,x]

end
end Ericksen.Plane.CylinderModes
