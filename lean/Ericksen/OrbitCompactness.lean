import Ericksen.PhaseRows
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
noncomputable section

def Cylinder.inner (c : Cylinder) : Cylinder := {c with radius := c.radius/2}

def OrbitEquations.split {c : Cylinder} {q : ℕ → Zoom} (raw : OrbitEquations c q) (n : ℕ) :=
  measuredRows (q n).a (q n).c (raw.lower₀ n) (raw.lower₁ n) (raw.source n) ((q n).m c.base)

def Zoom.scalar (q : Zoom) (p z : P) := freePart (q.a z) (q.c z) (phaseJac (q.phase p) z)

/-- Bounds on explicit row coefficients after solving the symbol, taken on
the outer open box. All spatial derivatives in the two bounds differentiate
known functions of the symbols, the divergence coefficients and the sources. -/
structure OrbitEquations.Controlled {c : Cylinder} {q : ℕ → Zoom} (raw : OrbitEquations c q) : Prop where
  smooth_b : ∀ n, ∀ z ∈ c.patch, ContDiffAt ℝ 4 (q n).b z
  smooth_normal : ∀ n, ∀ z ∈ c.patch, ContDiffAt ℝ 3 (fun x => normal ((q n).a x) ((q n).c x)) z
  elliptic : ∀ n, ∀ z ∈ c.patch, 0 < (q n).a z 0
  positive_det : ∀ n, ∀ z ∈ c.patch, 0 < discr ((q n).a z)
  independent : ∀ n, ∀ z ∈ c.patch, independent ((q n).a z) ((q n).c z)
  split_diff : ∀ n, ∀ z ∈ c.patch, ∀ i j a, DifferentiableAt ℝ (fun x => (raw.split n).row i j x a) z
  coefficients : ∃ K : ℝ, 0≤K ∧ ∀ n u, ‖u‖=1 →
    CoefficientBounds ((raw.split n).linear u) c.patch K ∧ CoefficientBounds ((raw.split n).force u) c.patch K

private lemma denominator {a c : Sym} (i : independent a c) : dot (normal a c) (normal a c) ≠ 0 :=
  fun h => i (dotProduct_self_eq_zero.mp h)

private lemma smooth_scalar (q : Zoom) (p z : P) (hf : ContDiffAt ℝ 4 q.b z)
    (sn : ContDiffAt ℝ 3 (fun x => normal (q.a x) (q.c x)) z) (indep : independent (q.a z) (q.c z)) :
    ContDiffAt ℝ 3 (q.scalar p) z := by
  have sf : ContDiffAt ℝ 4 (q.phase p) z := contDiffAt_const.smul hf
  have j (i k : Fin 2) : ContDiffAt ℝ 3 (fun x => phaseJac (q.phase p) x i k) z :=
    ((contDiffAt_pi.mp sf k).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have n := contDiffAt_pi.mp sn
  let N := fun x => normal (q.a x) (q.c x)
  have d : ContDiffAt ℝ 3 (fun x => dot (N x) (N x)) z := by
    exact (ContDiffAt.sum (fun i _ => (n i).mul (n i)))
  apply ContDiffAt.div _ d (denominator indep)
  change ContDiffAt ℝ 3 (fun x => dot (N x) ![phaseJac (q.phase p) x 0 0,phaseJac (q.phase p) x 0 1,phaseJac (q.phase p) x 1 1]) z
  simp [dot,Fin.sum_univ_three]
  exact (((n 0).mul (j 0 0)).add ((n 1).mul (j 0 1))).add ((n 2).mul (j 1 1))

/-- Uniform bound for the actual free scalar at the normalized base. Convergence
and independence of the limiting symbols suffice even when the initial phase
itself tends to zero. -/
theorem normalized_base_bound (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (h : ChartReadings c q)
    (smooth : ∀ n, DifferentiableAt ℝ (q n).b c.base) :
    ∃ K : ℝ, ∀ n, ‖((q n).phase c.base c.base,(q n).scalar c.base c.base)‖≤K := by
  let p := c.base
  let N := fun n => normal ((q n).a p) ((q n).c p)
  let T := normal c.sourceSymbol c.targetSymbol
  have hp : p ∈ c.patch := mem_ball_self rc.radius_pos
  have na := tendsto_pi_nhds.mp (h.symbol₀ p hp)
  have nb := tendsto_pi_nhds.mp (h.symbol₁ p hp)
  have nt : Tendsto N atTop (𝓝 T) := by
    apply tendsto_pi_nhds.mpr; intro i; fin_cases i <;> simp [N,T,normal,crossProduct,symbol] <;>
      repeat first | apply Filter.Tendsto.sub | apply Filter.Tendsto.mul | exact tendsto_const_nhds | exact na _ | exact nb _
  let weight := fun (v : Sym) => (|v 0|+|v 1|+|v 2|)/|dot v v|
  have den : Tendsto (fun n => dot (N n) (N n)) atTop (𝓝 (dot T T)) :=
    tendsto_finset_sum _ (fun i _ => (tendsto_pi_nhds.mp nt i).mul (tendsto_pi_nhds.mp nt i))
  have coord := tendsto_pi_nhds.mp nt
  have tw : Tendsto (fun n => weight (N n)) atTop (𝓝 (weight T)) :=
    (((coord 0).abs.add (coord 1).abs).add (coord 2).abs).div den.abs (abs_ne_zero.mpr (denominator rc.independent))
  obtain ⟨M,hM⟩ := (isBounded_range_of_tendsto _ tw).bddAbove
  refine ⟨max 1 M,?_⟩
  intro n
  let m := (q n).m p
  let f := (q n).phase p
  have amp := (amplitude_identity ((q n).b p) (D (q n).b p) _ (h.positive n)).2.2
  have actual : D f p=m⁻¹ • D (q n).b p := ((smooth n).hasFDerivAt.const_smul _).fderiv
  have sum : ‖f p‖+‖D f p‖+Real.sqrt ((q n).δ/m^2)=1 := by rw [actual]; exact amp
  have small : ‖D f p‖≤1 := by linarith [norm_nonneg (f p),Real.sqrt_nonneg ((q n).δ/m^2)]
  have df : DifferentiableAt ℝ f p := (smooth n).const_smul _
  have entry (i j : Fin 2) : |phaseJac f p i j|≤1 := by
    have eq := DFunLike.congr_fun ((hasFDerivAt_pi'.mp df.hasFDerivAt j).fderiv) (basisVector i)
    change phaseJac f p i j=D f p (basisVector i) j at eq
    rw [eq,← Real.norm_eq_abs]
    apply (norm_le_pi_norm _ j).trans
    apply ((D f p).le_of_opNorm_le small _).trans
    rw [one_mul]; apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k; simp [basisVector]; split <;> norm_num
  have bound (a : ℝ) (i j : Fin 2) : |a*phaseJac f p i j|≤|a| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (entry i j) (abs_nonneg a)
  have v : |(q n).scalar p p|≤weight (N n) := by
    change |dot (N n) ![phaseJac f p 0 0,phaseJac f p 0 1,phaseJac f p 1 1] / dot (N n) (N n)|≤_
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simp only [dot,Fin.sum_univ_three,cons_val_zero,cons_val_one,head_cons,cons_val_succ,cons_val_fin_one]
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (bound _ _ _) (bound _ _ _))) (bound _ _ _))
  apply max_le
  · exact (show ‖f p‖≤1 by linarith [norm_nonneg (D f p),Real.sqrt_nonneg ((q n).δ/m^2)]).trans (le_max_left ..)
  · exact (v.trans (hM (mem_range_self n))).trans (le_max_right ..)

private lemma enlarge (f : P → E) [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set P} {a b : ℝ}
    (h : CoefficientBounds f S a) (le : a≤b) : CoefficientBounds f S b :=
  ⟨h.smooth,(fun z hz => (h.value z hz).trans le),(fun z hz u hu => (h.first z hz u hu).trans le),
    (fun z hz u v hu hv => (h.second z hz u v hu hv).trans le)⟩

/-- H.1 in quotient coordinates, using the two explicitly solved coefficient
fields on the outer box. The theorem constructs their augmented system, obtains
the derivative bounds, and proves the three conclusions on the half-radius ball. -/
theorem phase_of_measured_rows (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (h : ChartReadings c q)
    (raw : OrbitEquations c q) (ctrl : raw.Controlled) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
      C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  have hsmall : c.inner.patch ⊆ c.patch := ball_subset_ball (by change c.radius/2≤c.radius; linarith [rc.radius_pos])
  have sub : closedBall c.base c.inner.radius ⊆ c.patch :=
    closedBall_subset_ball (by change c.radius/2<c.radius; linarith [rc.radius_pos])
  have hp : c.base ∈ c.patch := mem_ball_self rc.radius_pos
  have ri : c.inner.Regular := {rc with radius_pos := by change 0<c.radius/2; linarith [rc.radius_pos]}
  have hi : ChartReadings c.inner q :=
    ⟨h.small,h.positive,(fun z hz => h.eigenvalue z (hsmall hz)),(fun z hz => h.horizontal_limit z (hsmall hz)),
      (fun z hz => h.speed_limit z (hsmall hz)),(fun z hz => h.first_variation z (hsmall hz)),
      (fun z hz => h.symbol₀ z (hsmall hz)),(fun z hz => h.symbol₁ z (hsmall hz))⟩
  let rawi : OrbitEquations c.inner q :=
    ⟨raw.source,raw.lower₀,raw.lower₁,(fun z hz => raw.bound z (hsmall hz)),(fun z hz => raw.decay₀ z (hsmall hz)),
      (fun z hz => raw.decay₁ z (hsmall hz)),(fun z hz => raw.curl_eq z (hsmall hz)),(fun z hz => raw.div₀_eq z (hsmall hz)),
      (fun z hz => raw.div₁_eq z (hsmall hz))⟩
  obtain ⟨L,hl,H⟩ := ctrl.coefficients
  obtain ⟨M,bound⟩ := normalized_base_bound c q rc h (fun n => (ctrl.smooth_b n _ hp).differentiableAt (by norm_num))
  have state (n z) (hz : z ∈ c.patch) : ContDiffAt ℝ 3 (fun x => ((q n).phase c.base x,(q n).scalar c.base x)) z :=
    (contDiffAt_const.smul ((ctrl.smooth_b n z hz).of_le (by decide))).prodMk
      (smooth_scalar _ _ _ (ctrl.smooth_b n z hz) (ctrl.smooth_normal n z hz) (ctrl.independent n z hz))
  let aug : OrbitSystem c.inner q := {
    patch := c.patch, op := isOpen_ball, inside := sub, K := max L M, nonnegative := hl.trans (le_max_left ..),
    scalar := fun n => (q n).scalar c.base,base := fun n => (bound n).trans (le_max_right ..),smooth := state
    system := fun n => {
      coeff := (raw.split n).linear, force := (raw.split n).force
      coeff_bound := fun u hu => enlarge _ (H n u hu).1 (le_max_left ..)
      force_bound := fun u hu => enlarge _ (H n u hu).2 (le_max_left ..)
      law := fun z hz u _ => by
        apply split_prolongation
        · exact (state n z hz).fst.of_le (by decide)
        · exact (state n z hz).snd.differentiableAt (by norm_num)
        · exact ctrl.split_diff n z hz
        · exact (normal_det_neg _ _ (ctrl.elliptic n z hz) (ctrl.positive_det n z hz) (ctrl.independent n z hz)).ne
        · exact Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun y hy =>
            measured_split _ _ _ _ _ _ _ _ ((ctrl.smooth_b n y hy).differentiableAt (by norm_num))
              (ctrl.independent n y hy) (raw.curl_eq y hy n) (raw.div₀_eq y hy n) (raw.div₁_eq y hy n))
    }}
  exact phase_of_orbit_system c.inner q ri hi rawi aug

end
end Ericksen.Phase
