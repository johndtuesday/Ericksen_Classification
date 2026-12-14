import Ericksen.BracketZoomSelection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The Cartesian bracket field observed after recentering at z and zooming by
its positive value there. The observation is normalized by the same value. -/
def zoomBracketReading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E→ℝ) (z v : E) : ℝ :=
  B (z+(B z)⁻¹ • v)/B z

/-- In a real proper normed space the selected bracket zooms exhaust every fixed
ball. Their center readings are exactly one and every scaled ball has readings
bounded above by two. The physical radius is allowed to vary with the sequence. -/
theorem exhausting_bracket_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (B : ℕ→E→ℝ) (o : ℕ→E) (r : ℕ→ℝ) (pr : ∀ n,0<r n) (po : ∀ n,0<B n (o n))
    (cont : ∀ n,ContinuousOn (B n) (closedBall (o n) (r n)))
    (high : Tendsto (fun n=>B n (o n)*r n) atTop atTop) :
    ∃ z : ℕ→E,(∀ n,z n∈ball (o n) (r n)) ∧
      let β:=fun n=>B n (z n);let ρ:=fun n=>r n-dist (z n) (o n)
      (∀ n,0<β n ∧ 0<ρ n ∧ B n (o n)*r n≤β n*ρ n) ∧
      Tendsto (fun n=>β n*ρ n/2) atTop atTop ∧ (∀ n,zoomBracketReading (B n) (z n) 0=1) ∧
      (∀ n v,‖v‖≤β n*ρ n/2 → z n+(β n)⁻¹ • v∈ball (o n) (r n) ∧ zoomBracketReading (B n) (z n) v≤2) ∧
      ∀ R : ℝ,∀ᶠ n in atTop,∀ v∈closedBall (0:E) R,
        z n+(β n)⁻¹ • v∈ball (o n) (r n) ∧ zoomBracketReading (B n) (z n) v≤2 := by
  choose z hz pb center _ sub bd using fun n=>bracket_boundary_maximum (B n) (o n) (r n) (isCompact_closedBall ..) (pr n) (po n) (cont n)
  refine ⟨z,hz,fun n=>⟨pb n,sub_pos.mpr (mem_ball.mp (hz n)),center n⟩,?_⟩
  let β:=fun n=>B n (z n);let ρ:=fun n=>r n-dist (z n) (o n)
  have exh : Tendsto (fun n=>β n*ρ n/2) atTop atTop:=tendsto_atTop.mpr fun M=>by
    filter_upwards [(tendsto_atTop.mp high) (2*M)] with n hn
    linarith [center n,show B n (z n)*(r n-dist (z n) (o n))=β n*ρ n from rfl]
  have bounds (n : ℕ) (v : E) (h : ‖v‖≤β n*ρ n/2) :
      z n+(β n)⁻¹ • v∈ball (o n) (r n) ∧ zoomBracketReading (B n) (z n) v≤2:=by
    have bpos : 0<β n:=pb n
    have hx : z n+(β n)⁻¹ • v∈closedBall (z n) (ρ n/2):=by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bpos),inv_mul_eq_div]
      exact (div_le_iff₀ bpos).mpr (by linarith)
    exact ⟨sub n hx,(div_le_iff₀ bpos).mpr (bd n _ hx)⟩
  refine ⟨exh,fun n=>by simp [zoomBracketReading,(pb n).ne'],bounds,?_⟩
  intro R
  filter_upwards [tendsto_atTop.mp exh R] with n hn
  exact fun v hv=>bounds n v ((by simpa using hv : ‖v‖≤R).trans hn)

/-- A failure of a uniform radius-times-bracket bound supplies a sequence of
positive violations with products tending to infinity, without assuming a rate. -/
theorem bracket_violating_sequence {X : Type*} (U : Set X) (u B : X→ℝ) (pu : ∀ x∈U,0<u x)
    (bad : ¬∃ C : ℝ,∀ x∈U,u x*B x≤C) :
    ∃ x : ℕ→X,(∀ n,x n∈U ∧ 0<B (x n)) ∧ Tendsto (fun n=>B (x n)*(u (x n)/4)) atTop atTop := by
  have pick (n : ℕ) : ∃ x∈U,4*((n:ℝ)+1)<u x*B x:=by
    by_contra! hn;exact bad ⟨_,hn⟩
  choose x hx large using pick
  refine ⟨x,fun n=>⟨hx n,pos_of_mul_pos_right ((by positivity : 0<4*((n:ℝ)+1)).trans (large n)) (pu _ (hx n)).le⟩,?_⟩
  apply tendsto_atTop_mono (f:=fun n : ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n;linarith [large n]

/-- Bounded physical radii and diverging weighted products force the selected
bracket values to diverge and their inverse length scales to vanish. -/
theorem bracket_scale_vanishes (β ρ : ℕ→ℝ) (pb : ∀ n,0≤β n) {L : ℝ} (pL : 0<L) (bound : ∀ n,ρ n≤L)
    (large : Tendsto (fun n=>β n*ρ n/2) atTop atTop) :
    Tendsto β atTop atTop ∧ Tendsto (fun n=>(β n)⁻¹) atTop (𝓝 0) := by
  have high : Tendsto β atTop atTop:=tendsto_atTop.mpr fun M=>by
    filter_upwards [tendsto_atTop.mp large (M*L/2)] with n hn
    by_contra! lt
    have strict:=mul_lt_mul_of_pos_right lt pL
    linarith [mul_le_mul_of_nonneg_left (bound n) (pb n)]
  exact ⟨high,tendsto_inv_atTop_zero.comp high⟩

end
end Ericksen.Plane.Dilation
