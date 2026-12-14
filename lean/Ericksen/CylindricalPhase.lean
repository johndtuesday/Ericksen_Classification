import Ericksen.CylinderLimits
import Ericksen.PhaseCompact
import Ericksen.PhaseSystem
import Ericksen.PhaseSpeed

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
open scoped NNReal
noncomputable section

/-- Fixed tangent data on a log-polar ball. The two divergence symbols are
listed separately from the transverse metric pencil. -/
structure Cylinder where
  base : P
  radius : ℝ
  sourceMetric : Sym
  targetMetric : Sym
  sourceSymbol : Sym
  targetSymbol : Sym
  lo : ℝ
  hi : ℝ
  axial : ℝ
  targetSpeedSq : ℝ
  angular : ℝ
  shear : ℝ
  targetCos : ℝ
  targetSin : ℝ
  sourceCos : ℝ
  sourceSin : ℝ

def Cylinder.pencil (c : Cylinder) := c.targetMetric - c.axial • c.sourceMetric
def Cylinder.wave (c : Cylinder) := linearSpeed c.targetCos c.targetSin c.sourceCos c.sourceSin c.angular c.shear
def Cylinder.patch (c : Cylinder) := ball c.base c.radius

structure Cylinder.ShapeRegular (c : Cylinder) : Prop where
  radius_pos : 0 < c.radius
  elliptic : 0 < c.sourceSymbol 0
  symbol_det : 0 < discr c.sourceSymbol
  independent : independent c.sourceSymbol c.targetSymbol
  inverse : discr c.pencil ≠ 0
  target_positive : 0 < c.targetSpeedSq
  source_positive : 0 < discr c.sourceMetric
  ordered : c.lo ≤ c.hi
  roots : ∀ t, discr (c.targetMetric-t • c.sourceMetric) = discr c.sourceMetric*((c.lo-t)*(c.hi-t))
  angular_ne : c.angular ≠ 0
  nonaffine : c.shear ≠ 0 ∨ c.angular^2 ≠ 1

structure Cylinder.Regular (c : Cylinder) : Prop extends c.ShapeRegular where
  variation : ¬(c.targetCos=0 ∧ c.targetSin=0 ∧ c.sourceCos=0 ∧ c.sourceSin=0)

/-- Coordinates of one germ on the common box. The exact horizontal block
uses the two metrics, target speed, and the rank-one phase correction. -/
structure Zoom where
  b : P → P
  K : P → Sym
  N : P → Sym
  U : P → ℝ
  V : P → ℝ
  δ : ℝ
  a : P → Sym
  c : P → Sym

def Zoom.m (q : Zoom) (p : P) := ‖q.b p‖+‖D q.b p‖+Real.sqrt q.δ
def Zoom.phase (q : Zoom) (p : P) (z : P) := (q.m p)⁻¹ • q.b z
def Zoom.block (q : Zoom) (d : ℝ) (z : P) := horizontal (q.N z) (q.K z) d (q.V z) (q.b z)

structure ChartReadings (c : Cylinder) (q : ℕ → Zoom) : Prop where
  small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)
  positive : ∀ n, 0 < (q n).δ
  eigenvalue : ∀ z ∈ c.patch, ∀ᶠ n in atTop,
    (relativeBlock ((q n).block c.axial z) ((q n).b z) ((q n).U z) ((q n).V z) c.axial).det = 0
  horizontal_limit : ∀ z ∈ c.patch,
    Tendsto (fun n => (q n).block c.axial z) atTop (𝓝 (Real.exp (2*z 0) • c.pencil))
  speed_limit : ∀ z ∈ c.patch, Tendsto (fun n => (q n).V z) atTop (𝓝 c.targetSpeedSq)
  first_variation : ∀ z ∈ c.patch, Tendsto (fun n =>
    (((q n).V z-c.axial*(q n).U z)-((q n).V c.base-c.axial*(q n).U c.base))/(q n).δ)
    atTop (𝓝 (c.wave z-c.wave c.base))
  symbol₀ : ∀ z ∈ c.patch, Tendsto (fun n => (q n).a z) atTop (𝓝 c.sourceSymbol)
  symbol₁ : ∀ z ∈ c.patch, Tendsto (fun n => (q n).c z) atTop (𝓝 c.targetSymbol)

structure ChartLimits (c : Cylinder) (q : ℕ → Zoom) : Prop extends ChartReadings c q where
  estimates : ∃ A : ℝ, ∃ K : ℝ≥0, ∀ n, JetBounds ((q n).phase c.base) c.base c.radius A K
  curl_limit : ∀ z ∈ c.patch, Tendsto (fun n => curl (phaseJac ((q n).phase c.base) z)) atTop (𝓝 0)
  div₀ : ∀ z ∈ c.patch, Tendsto (fun n => contraction ((q n).a z) (phaseJac ((q n).phase c.base) z)) atTop (𝓝 0)
  div₁ : ∀ z ∈ c.patch, Tendsto (fun n => contraction ((q n).c z) (phaseJac ((q n).phase c.base) z)) atTop (𝓝 0)

private lemma coordinates_limit {f : ℕ → P → P} {g : P → P} {z : P}
    (h : Tendsto (fun n => D (f n) z) atTop (𝓝 (D g z)))
    (df : ∀ n, DifferentiableAt ℝ (f n) z) (dg : DifferentiableAt ℝ g z) :
    Tendsto (fun n => phaseJac (f n) z) atTop (𝓝 (phaseJac g z)) := by
  have entry (u : P → P) (du : DifferentiableAt ℝ u z) (i j : Fin 2) :
      phaseJac u z i j = D u z (basisVector i) j :=
    DFunLike.congr_fun (hasFDerivAt_pi'.mp du.hasFDerivAt j).fderiv (basisVector i)
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [entry _ (df _) i j,entry _ dg i j]
  exact tendsto_pi_nhds.mp (((ContinuousLinearMap.apply ℝ P (basisVector i)).continuous.continuousAt.tendsto).comp h) j

private lemma limit_contraction {a : ℕ → Sym} {J : ℕ → Rows} {A : Sym} {H : Rows}
    (h : Tendsto a atTop (𝓝 A)) (t : Tendsto J atTop (𝓝 H)) :
    Tendsto (fun n => contraction (a n) (J n)) atTop (𝓝 (contraction A H)) := by
  have s := tendsto_pi_nhds.mp h
  have d (i) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t i)
  exact (((s 0).mul (d 0 0)).add ((s 1).mul ((d 0 1).add (d 1 0)))).add ((s 2).mul (d 1 1))

private lemma reindex {c : Cylinder} {q : ℕ → Zoom} (h : ChartLimits c q) (φ : ℕ → ℕ)
    (t : Tendsto φ atTop atTop) : ChartLimits c (q ∘ φ) := by
  obtain ⟨A,K,bounds⟩ := h.estimates
  exact ⟨⟨h.small.comp t,(fun n => h.positive (φ n)),
    (fun z hz => t.eventually (h.eigenvalue z hz)),(fun z hz => (h.horizontal_limit z hz).comp t),
    (fun z hz => (h.speed_limit z hz).comp t),(fun z hz => (h.first_variation z hz).comp t),
    (fun z hz => (h.symbol₀ z hz).comp t),(fun z hz => (h.symbol₁ z hz).comp t)⟩,⟨A,K,fun n => bounds (φ n)⟩,
    (fun z hz => (h.curl_limit z hz).comp t),(fun z hz => (h.div₀ z hz).comp t),(fun z hz => (h.div₁ z hz).comp t)⟩

private lemma translated_affine (g : P → P) (p : P) (v : ℝ) (H : Sym) (B : Set P)
    (aff : ∀ z ∈ B, g z = g p + v • Matrix.of (symRows H) *ᵥ (z-p)) :
    ∃ e : P, ∀ z ∈ B, g z=affinePhase v H e z := by
  refine ⟨g p - v • Matrix.of (symRows H) *ᵥ p,?_⟩
  intro z hz; rw [aff z hz]
  funext i; fin_cases i <;> simp [affinePhase,symRows,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    vecHead,vecTail] <;> ring

/-- From the explicit quotient estimates and coefficient, speed and residual
limits, select a single C²-convergent subsequence, identify its constant unit
phase, and locate the axial stretch strictly between the transverse roots. -/
theorem cylindrical_subsequence (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (lim : ChartLimits c q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
      c.lo<c.axial ∧ c.axial<c.hi ∧
      Tendsto (fun n => (q (φ n)).m c.base^2/(q (φ n)).δ) atTop atTop ∧
      C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.patch := by
  let p := c.base
  let ρ := fun n => (q n).δ / (q n).m p^2
  have amp (n) := amplitude_identity ((q n).b p) (D (q n).b p) (q n).δ (lim.positive n)
  obtain ⟨r,_,α,hα,rconv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
    (x := ρ) (fun n => ⟨(amp n).2.1.1.le,(amp n).2.1.2⟩)
  obtain ⟨A,K,bounds⟩ := lim.estimates
  obtain ⟨β,hβ,g,reg,cv⟩ := compact_C2 (fun n => (q (α n)).phase p) p c.radius A rc.radius_pos K (fun n => bounds (α n))
  let φ := α ∘ β
  have mono : StrictMono φ := hα.comp hβ
  have seq := reindex lim φ mono.tendsto_atTop
  have ratios : Tendsto (fun n => ρ (φ n)) atTop (𝓝 r) := rconv.comp hβ.tendsto_atTop
  have hp : p ∈ c.patch := mem_ball_self rc.radius_pos
  have rg (z) (hz : z ∈ c.patch) (n) := (bounds (φ n)).reg z (ball_subset_closedBall hz)
  have laws (z) (hz : z ∈ c.patch) : curl (phaseJac g z)=0 ∧ contraction c.sourceSymbol (phaseJac g z)=0 ∧
      contraction c.targetSymbol (phaseJac g z)=0 := by
    have jac := coordinates_limit (cv.first.tendsto_at hz) (fun n => (rg z hz n).differentiableAt (by norm_num))
      ((reg z hz).differentiableAt (by norm_num))
    have xy (i) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp jac i)
    exact ⟨tendsto_nhds_unique ((xy 1 0).sub (xy 0 1)) (seq.curl_limit z hz),
      tendsto_nhds_unique (limit_contraction (seq.symbol₀ z hz) jac) (seq.div₀ z hz),
      tendsto_nhds_unique (limit_contraction (seq.symbol₁ z hz) jac) (seq.div₁ z hz)⟩
  obtain ⟨v,aff⟩ := frozen_affine c.patch isOpen_ball (convex_ball ..).isPreconnected p hp g
    c.sourceSymbol c.targetSymbol rc.elliptic rc.symbol_det rc.independent reg laws
  obtain ⟨e,ae⟩ := translated_affine g p v _ c.patch aff
  obtain ⟨r0,infty,v0,null⟩ := cylinder_subsequence p e c.pencil _ v c.targetSpeedSq c.axial
    c.targetCos c.targetSin c.sourceCos c.sourceSin c.angular c.shear r (fun n => (q (φ n)).block c.axial)
    (fun n => (q (φ n)).b) (fun n => (q (φ n)).U) (fun n => (q (φ n)).V) (fun n => (q (φ n)).m p)
    (fun n => (q (φ n)).δ) rc.inverse (normal_det_neg _ _ rc.elliptic rc.symbol_det rc.independent).ne
    rc.target_positive.ne' rc.angular_ne rc.nonaffine rc.variation
    (Eventually.of_forall fun n => ⟨(amp (φ n)).1,lim.positive _⟩) ratios
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hp) fun z hz => ⟨seq.eigenvalue z hz,seq.horizontal_limit z hz,
      ae z hz ▸ cv.value.tendsto_at hz,seq.speed_limit z hz,seq.first_variation z hz⟩)
  have eq (z) (hz : z ∈ c.patch) : g z=e := by
    rw [ae z hz]; funext i; fin_cases i <;> simp [affinePhase,v0]
  have germ (z) (hz : z ∈ c.patch) : g =ᶠ[𝓝 z] fun _ => e :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => eq y hy
  have dg (z) (hz : z ∈ c.patch) : D g z=D (fun _ => e) z := (germ z hz).fderiv_eq
  have ddg (z) (hz : z ∈ c.patch) : DD g z=DD (fun _ => e) z := by
    have ed : D g =ᶠ[𝓝 z] D (fun _ => e) := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => dg y hy
    exact ed.fderiv_eq
  have fixed : C2Converges (fun n => (q (φ n)).phase p) (fun _ => e) c.patch :=
    ⟨cv.value.congr_right eq,cv.first.congr_right dg,cv.second.congr_right ddg⟩
  have derivative (n) : D ((q n).phase p) p = ((q n).m p)⁻¹ • D (q n).b p := by
    have h := ((bounds n).reg p (mem_closedBall_self rc.radius_pos.le)).differentiableAt (by norm_num)
    have nz : (q n).m p ≠ 0 := (amp n).1.ne'
    have actual : DifferentiableAt ℝ (q n).b p := by
      change DifferentiableAt ℝ (fun x => ((q n).m p)⁻¹ • (q n).b x) p at h
      have equal : (fun x => (q n).m p • (((q n).m p)⁻¹ • (q n).b x)) = (q n).b := by
        funext x; rw [smul_smul,mul_inv_cancel₀ nz,one_smul]
      exact equal ▸ h.const_smul ((q n).m p)
    exact (actual.hasFDerivAt.const_smul _).fderiv
  have unit := normalized_nonzero (fun n => (q (φ n)).phase p p) (fun n => D ((q (φ n)).phase p) p) (fun n => ρ (φ n)) e
    (Eventually.of_forall fun n => by dsimp only; rw [derivative]; exact (amp (φ n)).2.2)
    (fixed.value.tendsto_at hp) (by simpa [D] using fixed.first.tendsto_at hp) (r0 ▸ ratios)
  have middle := middle_of_null c.targetMetric c.sourceMetric c.lo c.hi c.axial e rc.ordered rc.source_positive
    rc.roots rc.inverse (fun he => by simp [he] at unit) null
  exact ⟨φ,mono,e,unit,null,middle.1,middle.2,infty,fixed⟩

/-- Divergence holds along the whole sequence, while the unit covector is
asserted only after extraction. -/
theorem cylindrical_phase (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (lim : ChartLimits c q) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧
      c.lo<c.axial ∧ c.axial<c.hi ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P,
        ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.patch := by
  obtain ⟨φ,m,e,nul,qf,lo,hi,_,cv⟩ := cylindrical_subsequence c q rc lim
  refine ⟨tendsto_of_subseq_tendsto ?_,lo,hi,φ,m,e,nul,qf,cv⟩
  intro s hs
  obtain ⟨j,_,_,_,_,_,_,div,_⟩ := cylindrical_subsequence c (q ∘ s) rc (reindex lim s hs)
  exact ⟨j,div⟩

end
end Ericksen.Phase
