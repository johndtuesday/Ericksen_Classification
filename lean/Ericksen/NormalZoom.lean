import Ericksen.RulerTangent

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local
noncomputable section

/-- A based two-body zoom measured on one common box. The normal planes,
orientation and fixed tangent constants are specified geometrically.
The two pressure balances are supplied separately to the phase theorem. -/
structure NormalZoom (c : Cylinder) (q : ℕ → Zoom) where
  small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)
  positive : ∀ n, 0<(q n).δ
  source : BasedRuler c q (fun n => (q n).U) 1 0
  target : BasedRuler c q (fun n => (q n).V) c.angular c.shear
  source_bounds : source.SectionBounds
  target_bounds : target.SectionBounds
  source_plane : NormalPlane source
  target_plane : NormalPlane target
  placement : ∀ n, OrbitPlacement c.patch (source.sectionAt n) (target.sectionAt n)
  orient : ∀ x∈c.patch, ∀ᶠ n in atTop, 0≤(source.sectionAt n).density x
  eigen : ∀ x∈c.patch, ∀ᶠ n in atTop,
    (spatialB (placement n).chart ((target.sectionAt n).position x)-c.axial • (1:Mat)).det=0
  source_coeff : c.axial • gradientCoeffs source.velocity source.rotation source.plane = ![c.sourceCos,c.sourceSin]
  target_coeff : gradientCoeffs target.velocity target.rotation target.plane = ![c.targetCos,c.targetSin]
  axial_ne : c.axial≠0
  floor : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε≤max ‖source.reading n‖ ‖target.reading n‖
  source_metric : c.sourceMetric=planeMetric source_plane.scale 1 0
  target_metric : c.targetMetric=planeMetric target_plane.scale c.angular c.shear
  target_sq : c.targetSpeedSq=dot target.velocity target.velocity
  symbol₀ : c.sourceSymbol=fluxSymbol (Real.sqrt (dot source.velocity source.velocity*discr c.sourceMetric))
    c.targetSpeedSq c.sourceMetric
  symbol₁ : c.targetSymbol=fluxSymbol (Real.sqrt (dot source.velocity source.velocity*discr c.sourceMetric))
    (dot source.velocity source.velocity) c.targetMetric
  K : ∀ n x, x∈c.patch → (q n).K x=(source.sectionAt n).metric x
  N : ∀ n x, x∈c.patch → (q n).N x=(target.sectionAt n).metric x
  phase : ∀ n x, x∈c.patch → (q n).b x=(target.sectionAt n).connection x-(source.sectionAt n).connection x
  first : ∀ n x, x∈c.patch → (q n).a x=fluxSymbol ((source.sectionAt n).density x)
    ((target.sectionAt n).speed x) ((source.sectionAt n).metric x)
  second : ∀ n x, x∈c.patch → (q n).c x=fluxSymbol ((source.sectionAt n).density x)
    ((source.sectionAt n).speed x) ((target.sectionAt n).metric x)

private lemma separated_ne {S} {f : ℕ → P → ℝ} (sep : Separated S f) {x} (hx : x∈S) (n) : f n x≠0 := by
  obtain ⟨ε,he,fl⟩ := sep
  exact abs_pos.mp (he.trans_le (fl n x hx))

def NormalZoom.readings {c q} (z : NormalZoom c q) (shape : c.ShapeRegular) : DevelopedReadings c q := by
  refine ⟨z.small,z.positive,z.source,z.target,z.source_coeff,z.target_coeff,z.axial_ne,z.floor,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro x hx
    have s := ruler_geometry_limits z.source z.source_bounds z.source_plane z.small hx
    have t := ruler_geometry_limits z.target z.target_bounds z.target_plane z.small hx
    rw [← z.source_metric] at s
    rw [← z.target_metric] at t
    have u := ruler_speed_limit z.source z.small hx
    have v := ruler_speed_limit z.target z.small hx
    rw [← z.target_sq] at v
    have us := fun n => separated_ne z.source_bounds.speed_floor hx n
    have ut := fun n => separated_ne z.target_bounds.speed_floor hx n
  · filter_upwards [z.eigen x hx] with n hn
    change (relativeBlock (horizontal _ _ _ _ _) _ _ _ _).det=0
    have eu : (q n).U x=(z.source.sectionAt n).speed x := z.source.realize n x hx
    have ev : (q n).V x=(z.target.sectionAt n).speed x := z.target.realize n x hx
    rw [z.K n x hx,z.N n x hx,z.phase n x hx,eu,ev]
    exact placement_eigenvalue Metric.isOpen_ball (z.placement n) hx
      ((z.source_bounds.positions.regular n x hx).of_le (by decide))
      ((z.target_bounds.positions.regular n x hx).differentiableAt (by norm_num)) (us n) (ut n) _ hn
  · exact s.2.congr (fun n => (z.K n x hx).symm)
  · exact t.2.congr (fun n => (z.N n x hx).symm)
  · simpa only [sub_zero] using (t.1.sub s.1).congr (fun n => (z.phase n x hx).symm)
  · exact v.congr (fun n => (z.target.realize n x hx).symm)
  · rw [z.symbol₀]
    exact (flux_limit (Real.exp_pos _).ne' shape.source_positive.ne' (density_limit _ _ _ _ (Real.exp_pos _)
      us (z.orient x hx) u s.2) v s.2).congr (fun n => (z.first n x hx).symm)
  · rw [z.symbol₁]
    have ng : discr c.targetMetric≠0 := by
      rw [z.target_metric,planeMetric,discr_scale]
      apply mul_ne_zero (pow_ne_zero 2 z.target_plane.positive.ne')
      change (1+c.shear^2)*c.angular^2-(c.shear*c.angular)^2≠0
      convert pow_ne_zero 2 shape.angular_ne using 1; ring
    exact (flux_limit (Real.exp_pos _).ne' ng (density_limit _ _ _ _ (Real.exp_pos _)
      us (z.orient x hx) u s.2) u t.2).congr (fun n => (z.second n x hx).symm)

/-- All three H.1 conclusions on the half-radius ball for actual matched
placements, with Cartesian pressure equilibria and scaled slopes on the sections. -/
theorem phase_of_normal_zoom (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular) (z : NormalZoom c q)
    (plus minus : ℝ) (p : ∀ n, SectionPressure (z.placement n).forward ((q n).δ*plus))
    (r : ∀ n, SectionPressure (z.placement n).backward ((q n).δ*minus)) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch :=
  phase_of_matched_placements c q shape (z.readings shape)
    ⟨z.source_bounds,z.target_bounds,z.phase,z.first,z.second,plus,minus⟩ z.placement p r

end
end Ericksen.Phase
