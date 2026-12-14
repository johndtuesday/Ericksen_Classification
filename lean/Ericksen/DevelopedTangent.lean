import Ericksen.OrbitCompactness

namespace Ericksen.Phase
open Filter Topology Matrix Set Metric Ericksen.Local Ericksen.Frame
noncomputable section

/-- Planar log-polar development. A fixed scale or orthogonal change of plane
coordinates can be included in the Cartesian embedding. -/
def planar (M L : ℝ) (z : P) : P :=
  ![Real.exp (z 0)*Real.cos (M*z 1+L*z 0),Real.exp (z 0)*Real.sin (M*z 1+L*z 0)]

def gradientCoeffs (Y : V) (A : V →L[ℝ] V) (E : P →L[ℝ] V) : P :=
  fun i => 2*dot Y (A (E (basisVector i)))

/-- One actual Cartesian generator in each based chart, before taking its
squared speed. The two bodies can have different base velocities, spins,
plane embeddings and developed displacements. -/
structure BasedRuler (c : Cylinder) (q : ℕ → Zoom) (speed : ℕ → P → ℝ) (M L : ℝ) where
  gen : ℕ → Generator 0
  origin : ℕ → V
  displacement : ℕ → P → V
  plane : P →L[ℝ] V
  velocity : V
  rotation : V →L[ℝ] V
  based : ∀ n, displacement n c.base=0
  realize : ∀ n, ∀ z ∈ c.patch, speed n z = speedSq (gen n) (origin n+(q n).δ • displacement n z)
  base_limit : Tendsto (fun n => (gen n).field (origin n)) atTop (𝓝 velocity)
  spin_limit : Tendsto (fun n => (gen n).rotation) atTop (𝓝 rotation)
  displacement_limit : ∀ z ∈ c.patch, Tendsto (fun n => displacement n z) atTop
    (𝓝 (plane (planar M L z-planar M L c.base)))

private lemma apply_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → E →L[ℝ] F} {v : ℕ → E} {A : E →L[ℝ] F} {w : E}
    (h : Tendsto a atTop (𝓝 A)) (k : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => a n (v n)) atTop (𝓝 (A w)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds k)

private lemma pairing (Y : V) (A : V →L[ℝ] V) (E : P →L[ℝ] V) (u : P) :
    2*dot Y (A (E u))=gradientCoeffs Y A E 0*u 0+gradientCoeffs Y A E 1*u 1 := by
  have eq : u=u 0 • basisVector 0+u 1 • basisVector 1 := by funext i; fin_cases i <;> simp [basisVector]
  conv_lhs => rw [eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  simp [gradientCoeffs,dot,Fin.sum_univ_three]; ring

theorem ruler_speed_variation (c : Cylinder) (q : ℕ → Zoom) (speed : ℕ → P → ℝ) (M L : ℝ)
    (r : BasedRuler c q speed M L) (hp : c.base ∈ c.patch) (z : P) (hz : z ∈ c.patch)
    (pos : ∀ n, 0<(q n).δ) (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) :
    let a := gradientCoeffs r.velocity r.rotation r.plane
    let w := fun x : P => Real.exp (x 0)*harmonic (a 0) (a 1) (M*x 1+L*x 0)
    Tendsto (fun n => (speed n z-speed n c.base)/(q n).δ) atTop (𝓝 (w z-w c.base)) := by
  have w := zoom_speed_limit r.gen r.origin (fun n => r.displacement n z) (fun n => (q n).δ)
    _ _ (Eventually.of_forall fun n => (pos n).ne') small r.base_limit (apply_limit r.spin_limit (r.displacement_limit z hz))
  simp only [r.realize _ z hz,r.realize _ c.base hp,r.based,smul_zero,add_zero]
  convert w using 2
  rw [pairing]
  simp [planar,harmonic]; ring

def BasedRuler.reading {c q speed M L} (r : BasedRuler c q speed M L) (n : ℕ) : P :=
  gradientCoeffs ((r.gen n).field (r.origin n)) (r.gen n).rotation r.plane

theorem reading_tendsto {c q speed M L} (r : BasedRuler c q speed M L) :
    Tendsto r.reading atTop (𝓝 (gradientCoeffs r.velocity r.rotation r.plane)) := by
  apply tendsto_pi_nhds.mpr; intro i
  have w := apply_limit r.spin_limit (tendsto_const_nhds (x := r.plane (basisVector i)))
  exact (tendsto_finset_sum Finset.univ (fun j _ =>
    (tendsto_pi_nhds.mp r.base_limit j).mul (tendsto_pi_nhds.mp w j))).const_mul 2

/-- Pointwise metric and symbol readings, before inferring any speed difference
or lower bound on its limiting Cartesian coefficients. -/
structure DevelopedReadings (c : Cylinder) (q : ℕ → Zoom) where
  small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)
  positive : ∀ n, 0<(q n).δ
  source : BasedRuler c q (fun n => (q n).U) 1 0
  target : BasedRuler c q (fun n => (q n).V) c.angular c.shear
  source_coeff : c.axial • gradientCoeffs source.velocity source.rotation source.plane = ![c.sourceCos,c.sourceSin]
  target_coeff : gradientCoeffs target.velocity target.rotation target.plane = ![c.targetCos,c.targetSin]
  axial_ne : c.axial ≠ 0
  floor : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε≤max ‖source.reading n‖ ‖target.reading n‖
  eigenvalue : ∀ z ∈ c.patch, ∀ᶠ n in atTop,
    (relativeBlock ((q n).block c.axial z) ((q n).b z) ((q n).U z) ((q n).V z) c.axial).det=0
  source_metric : ∀ z ∈ c.patch, Tendsto (fun n => (q n).K z) atTop (𝓝 (Real.exp (2*z 0) • c.sourceMetric))
  target_metric : ∀ z ∈ c.patch, Tendsto (fun n => (q n).N z) atTop (𝓝 (Real.exp (2*z 0) • c.targetMetric))
  vanishing : ∀ z ∈ c.patch, Tendsto (fun n => (q n).b z) atTop (𝓝 0)
  target_speed : ∀ z ∈ c.patch, Tendsto (fun n => (q n).V z) atTop (𝓝 c.targetSpeedSq)
  symbol₀ : ∀ z ∈ c.patch, Tendsto (fun n => (q n).a z) atTop (𝓝 c.sourceSymbol)
  symbol₁ : ∀ z ∈ c.patch, Tendsto (fun n => (q n).c z) atTop (𝓝 c.targetSymbol)

theorem developed_readings (c : Cylinder) (q : ℕ → Zoom) (rc : c.ShapeRegular) (h : DevelopedReadings c q) :
    c.Regular ∧ ChartReadings c q := by
  let G := gradientCoeffs h.source.velocity h.source.rotation h.source.plane
  let F := gradientCoeffs h.target.velocity h.target.rotation h.target.plane
  have s₀ : c.axial*G 0=c.sourceCos := congrFun h.source_coeff 0
  have s₁ : c.axial*G 1=c.sourceSin := congrFun h.source_coeff 1
  have t₀ : F 0=c.targetCos := congrFun h.target_coeff 0
  have t₁ : F 1=c.targetSin := congrFun h.target_coeff 1
  have hp : c.base ∈ c.patch := mem_ball_self rc.radius_pos
  refine ⟨⟨rc,?_⟩,⟨h.small,h.positive,h.eigenvalue,(fun z hz => horizontal_of_metrics c q z
    (h.source_metric z hz) (h.target_metric z hz) (h.target_speed z hz) (h.vanishing z hz)),
    h.target_speed,?_,h.symbol₀,h.symbol₁⟩⟩
  · rintro ⟨a,b,k,l⟩
    have g : G=0 := by
      funext i; fin_cases i
      · exact (mul_eq_zero.mp (s₀.trans k)).resolve_left h.axial_ne
      · exact (mul_eq_zero.mp (s₁.trans l)).resolve_left h.axial_ne
    have f : F=0 := by funext i; fin_cases i; exact t₀.trans a; exact t₁.trans b
    obtain ⟨ε,he,fl⟩ := h.floor
    have ls : Tendsto h.source.reading atTop (𝓝 G) := reading_tendsto _
    have lt : Tendsto h.target.reading atTop (𝓝 F) := reading_tendsto _
    have le := le_of_tendsto_of_tendsto tendsto_const_nhds (ls.norm.max lt.norm) fl
    simp [g,f] at le; linarith
  · intro z hz
    have src := ruler_speed_variation c q _ 1 0 h.source hp z hz h.positive h.small
    have tgt := ruler_speed_variation c q _ _ _ h.target hp z hz h.positive h.small
    have lim := tgt.sub (src.const_mul c.axial)
    convert lim using 1
    · funext n; ring
    · congr 1
      simp [Cylinder.wave,linearSpeed,speedWave,harmonic,← s₀,← s₁,← t₀,← t₁,G,F]; ring

/-- With the declared based Euclidean and quotient data the speed comparison,
the nonzero limiting variation, the prolonged estimates, and all three
conclusions of the cylindrical tangent lemma follow. -/
theorem phase_of_developed_tangent (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular)
    (dev : DevelopedReadings c q) (raw : OrbitEquations c q) (ctrl : raw.Controlled) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  obtain ⟨rc,h⟩ := developed_readings c q shape dev
  exact phase_of_measured_rows c q rc h raw ctrl

end
end Ericksen.Phase
