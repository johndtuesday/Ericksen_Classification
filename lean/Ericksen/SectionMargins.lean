import Ericksen.SectionArea

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Positive lower bounds for the absolute values of the pointwise limits
on a bounded ball give one uniform tail if the derivatives have a common bound. -/
theorem uniform_margin_on_ball {p : P} {R : ℝ} {f : ℕ → P → ℝ} {g : P → ℝ}
    (jets : UniformJets 1 (ball p R) f) {a : ℝ} (pos : 0<a)
    (lim : ∀ y∈ball p R, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (floor : ∀ y∈ball p R, a≤|g y|) :
    ∀ᶠ n in atTop, ∀ y∈ball p R, a/2≤|f n y| := by
  obtain ⟨K,hK,bd⟩ := jets.derivative.values
  have lip (n) : LipschitzOnWith ⟨K,hK⟩ (f n) (ball p R) := by
    apply (convex_ball p R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => (jets.regular n x hx).differentiableAt le_rfl
    · intro x hx; exact ContinuousLinearMap.opNorm_le_of_unit_norm hK (fun u hu => bd (n,⟨u,hu.le⟩) x hx)
  let r := a/(4*(K+1))
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨T,sub,finite,cov⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall p R).totallyBounded.subset ball_subset_closedBall) r hr
  have base : ∀ᶠ n in atTop, ∀ z∈T, 3*a/4 < |f n z| :=
    finite.eventually_all.mpr (fun z hz => (lim z (sub hz)).abs.eventually (Ioi_mem_nhds (by linarith [floor z (sub hz)])))
  filter_upwards [base] with n hn y hy
  obtain ⟨z,hz,close⟩ := mem_iUnion₂.mp (cov hy)
  have d := (lip n).dist_le_mul y hy z (sub hz)
  change dist (f n y) (f n z)≤K*dist y z at d
  change dist y z<r at close
  have r_eq : 4*(K+1)*r=a := by dsimp [r]; field_simp
  have cmp := abs_sub_abs_le_abs_sub (f n z) (f n y)
  rw [abs_sub_comm (f n z) (f n y),← Real.dist_eq] at cmp
  nlinarith [hn z hz,mul_le_mul_of_nonneg_left close.le hK]

/-- Bounds for squared speed and signed density use only Cartesian jets.
They precede all divisions by the speed or horizontal determinant. -/
theorem SectionDevelopment.raw_jets {c s M L} (w : SectionDevelopment c s M L)
    (small : Tendsto (fun n => (s n).scale) atTop (𝓝 0)) :
    UniformJets 4 c.patch (fun n => (s n).speed) ∧ UniformJets 4 c.patch (fun n => (s n).density) := by
  have op : IsOpen c.patch := isOpen_ball
  have spin := bounded_sequence w.spin_limit
  have rot := w.positions.paramMap op (fun n => (s n).generator.rotation) spin
  have a : UniformJets 5 c.patch (fun n _ => (s n).scale) := UniformJets.param _ (bounded_sequence small)
  have v := UniformJets.param (k := 5) (S := c.patch) _ (bounded_sequence w.base_limit)
  have sc : UniformJets 5 c.patch (fun n y => (s n).scale • (s n).generator.rotation ((s n).position y)) := by
    apply UniformJets.pi op; intro i; exact a.mul op (rot.map op (ContinuousLinearMap.proj i))
  have vel := ((v.add op sc).congrOn op (fun n y _ => ((s n).velocity_eq y).symm)).lower
  have T (i) : UniformJets 4 c.patch (fun n => (s n).tangent i) := w.positions.basisPartial i
  have cr : UniformJets 4 c.patch (fun n y => crossProduct ((s n).tangent 0 y) ((s n).tangent 1 y)) := by
    apply UniformJets.pi op; intro i
    have a (k) (j : Fin 3) := (T k).map op (ContinuousLinearMap.proj (R := ℝ) j)
    fin_cases i <;> exact ((a _ _).mul op (a _ _)).sub op ((a _ _).mul op (a _ _))
  exact ⟨dot_family op vel vel,dot_family op vel cr⟩

/-- A positive limiting orbit speed, a scaled horizontal limiting plane,
and a nonzero angular coordinate imply uniform denominator margins on
the full fixed ball for a single tail. -/
theorem SectionDevelopment.margin_tail {c s M L} (w : SectionDevelopment c s M L)
    (small : Tendsto (fun n => (s n).scale) atTop (𝓝 0))
    (pv : 0<dot w.velocity w.velocity) (nm : M≠0) :
    ∃ u d : ℝ, 0<u ∧ 0<d ∧ ∀ᶠ n in atTop, ∀ x∈c.patch, u≤|(s n).speed x| ∧ d≤|discr ((s n).metric x)| := by
  let q := fun n => sectionZoom (s n) (s n)
  let r := w.ruler q (fun _ => rfl)
  let U := dot w.velocity w.velocity
  let A := M*planeArea w.plane w.velocity
  have pa : A≠0 := by
    apply mul_ne_zero nm
    intro zero
    have sq := w.area_sq
    rw [zero,zero_pow (by decide : 2≠0)] at sq
    exact (mul_pos (pow_pos w.positive _) pv).ne' sq.symm
  let d := Real.exp (2*(c.base 0-c.radius))*|A|
  have pd : 0<d := mul_pos (Real.exp_pos _) (abs_pos.mpr pa)
  have jets := w.raw_jets small
  have lu (x) (hx : x∈c.patch) : Tendsto (fun n => (s n).speed x) atTop (𝓝 U) := by
    simpa only [show ∀ n, r.sectionAt n=s n from w.section_eq (fun _ => rfl)] using ruler_speed_limit r small hx
  have uu := uniform_margin_on_ball jets.1.lower.lower.lower pv lu (fun _ _ => le_abs_self U)
  have dd : ∀ᶠ n in atTop, ∀ x∈c.patch, d/2≤|(s n).density x| := by
    apply uniform_margin_on_ball jets.2.lower.lower.lower pd (fun _ hx => w.density_limit small hx)
    intro x hx
    have dist : ‖x-c.base‖<c.radius := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx)
    have coord := norm_le_pi_norm (x-c.base) 0
    change |x 0-c.base 0|≤_ at coord
    have l : c.base 0-c.radius≤x 0 := by linarith [(abs_le.mp (coord.trans dist.le)).1]
    change Real.exp _*|A|≤_
    rw [mul_assoc,abs_mul (Real.exp (2*x 0)),abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  obtain ⟨B,hB,b⟩ := jets.1.values
  refine ⟨U/2,(d/2)^2/(B+1),half_pos pv,div_pos (pow_pos (half_pos pd) _) (by positivity),?_⟩
  filter_upwards [uu,dd] with n hu hd x hx
  have nz := abs_pos.mp ((half_pos pv).trans_le (hu x hx))
  have sq := congrArg abs (density_square (s n) x nz)
  rw [abs_sq,abs_mul] at sq
  refine ⟨hu x hx,(div_le_iff₀ (by positivity : 0<B+1)).mpr ?_⟩
  have bn : |(s n).speed x|≤B := b n x hx
  have cmp := mul_le_mul_of_nonneg_right bn (abs_nonneg (discr ((s n).metric x)))
  nlinarith [sq,abs_nonneg (discr ((s n).metric x)),sq_abs ((s n).density x),
    sq_le_sq₀ (half_pos pd).le (abs_nonneg ((s n).density x)) |>.mpr (hd x hx)]

end
end Ericksen.Phase
