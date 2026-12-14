import Ericksen.OrbitConnection

namespace Ericksen.Phase
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I : Type} {S : Set P}

theorem UniformJets.paramMap (op : IsOpen S) (T : I → E →L[ℝ] F)
    (hT : ∃ K : ℝ, 0≤K ∧ ∀ i, ‖T i‖≤K) {f : I → P → E} (h : UniformJets k S f) :
    UniformJets k S (fun i x => T i (f i x)) := by
  induction k generalizing I
  all_goals
    obtain ⟨K,hK,t⟩ := hT
    obtain ⟨B,hB,le⟩ := h.values
    have v : UniformValues S (fun i x => T i (f i x)) := ⟨K*B,mul_nonneg hK hB,
      fun i x hx => ((T i).le_opNorm _).trans (mul_le_mul (t i) (le i x hx) (norm_nonneg _) hK)⟩
    have reg (i x) (hx : x ∈ S) := (T i).contDiff.contDiffAt.comp x (h.regular i x hx)
  case zero => exact ⟨reg,v⟩
  case succ n ih =>
    have d := ih (fun i : I × UnitDirection => T i.1) ⟨K,hK,fun i => t i.1⟩ h.derivative
    refine ⟨reg,v,(d.congrOn op (g := spatialDerivative (fun i x => T i (f i x))) ?_).bounds⟩
    intro i x hx
    exact (DFunLike.congr_fun ((T i.1).hasFDerivAt.comp x
      ((h.regular i.1 x hx).differentiableAt (by simp)).hasFDerivAt).fderiv i.2.1).symm

theorem dot_family (op : IsOpen S) {a b : I → P → V} (ha : UniformJets k S a) (hb : UniformJets k S b) :
    UniformJets k S (fun n x => dot (a n x) (b n x)) :=
  UniformJets.sum op Finset.univ _ (fun j _ => (ha.map op (ContinuousLinearMap.proj j)).mul op
    (hb.map op (ContinuousLinearMap.proj j)))

omit [NormedSpace ℝ E] in
theorem bounded_sequence {u : ℕ → E} {e : E} (h : Tendsto u atTop (𝓝 e)) :
    ∃ B : ℝ, 0≤B ∧ ∀ n, ‖u n‖≤B := by
  obtain ⟨B,hB⟩ := (isBounded_range_of_tendsto _ h.norm).bddAbove
  have le (n) : ‖u n‖ ≤ B := hB (mem_range_self n)
  exact ⟨B,(norm_nonneg _).trans (le 0),le⟩

def BasedRuler.sectionAt {c q speed M L} (r : BasedRuler c q speed M L) (n : ℕ) : OrbitSection :=
  ⟨r.gen n,r.origin n,(q n).δ,r.displacement n⟩

def OrbitSection.density (s : OrbitSection) (x : P) :=
  dot (s.velocity x) (crossProduct (s.tangent 0 x) (s.tangent 1 x))

/-- Hypotheses on original Cartesian positions and the two scalar Gram
denominators on the chosen quotient box. -/
structure BasedRuler.SectionBounds {c q speed M L} (r : BasedRuler c q speed M L) : Prop where
  positions : UniformJets 5 c.patch r.displacement
  speed_floor : Separated c.patch (fun n => (r.sectionAt n).speed)
  metric_floor : Separated c.patch (fun n x => discr ((r.sectionAt n).metric x))

structure SectionQuantities (S : Set P) (s : ℕ → OrbitSection) : Prop where
  speed : UniformJets 4 S (fun n => (s n).speed)
  metric : ∀ i, UniformJets 4 S (fun n x => (s n).metric x i)
  connection : UniformJets 4 S (fun n => (s n).connection)
  density : UniformJets 4 S (fun n => (s n).density)
  curvature : UniformJets 4 S (fun n => (s n).curvatureCoeff)

theorem section_quantities {c q speed M L} (r : BasedRuler c q speed M L) (b : r.SectionBounds)
    (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) : SectionQuantities c.patch r.sectionAt := by
  have op : IsOpen c.patch := isOpen_ball
  let s := r.sectionAt
  have spin := bounded_sequence r.spin_limit
  have rotated := b.positions.paramMap op (fun n => (r.gen n).rotation) spin
  have Y : UniformJets 4 c.patch (fun n => (s n).velocity) := by
    have scale : UniformJets 5 c.patch (fun n _ => (q n).δ) := UniformJets.param _ (bounded_sequence small)
    have v := (UniformJets.param (k := 5) (S := c.patch) _ (bounded_sequence r.base_limit))
    have scaled : UniformJets 5 c.patch (fun n x => (q n).δ • (r.gen n).rotation (r.displacement n x)) := by
      apply UniformJets.pi op; intro j
      exact scale.mul op (rotated.map op (ContinuousLinearMap.proj j))
    exact ((v.add op scaled).congrOn op (fun n x _ => ((s n).velocity_eq x).symm)).lower
  have T (i) : UniformJets 4 c.patch (fun n => (s n).tangent i) := b.positions.basisPartial i
  have U := dot_family op Y Y
  have Ui := U.inv op b.speed_floor
  have mixed (i) := dot_family op Y (T i)
  have G (i j : Fin 2) : UniformJets 4 c.patch (fun n => (s n).gramEntry i j) := by
    simpa only [OrbitSection.gramEntry,div_eq_mul_inv] using
      (dot_family op (T i) (T j)).sub op (((mixed i).mul op (mixed j)).mul op Ui)
  have A (i : Fin 2) : UniformJets 4 c.patch (fun n x => (s n).connection x i) := by
    simpa only [OrbitSection.connection,div_eq_mul_inv] using (mixed i).mul op Ui
  have rot (i) := (T i).paramMap op (fun n => (r.gen n).rotation) spin
  have cr : UniformJets 4 c.patch (fun n x => crossProduct ((s n).tangent 0 x) ((s n).tangent 1 x)) := by
    apply UniformJets.pi op; intro i
    have t (k) (j : Fin 3) := (T k).map op (ContinuousLinearMap.proj (R := ℝ) j)
    fin_cases i <;> exact ((t 0 _).mul op (t 1 _)).sub op ((t 0 _).mul op (t 1 _))
  refine ⟨U,?_,UniformJets.pi op A,dot_family op Y cr,?_⟩
  · intro i; fin_cases i <;> exact G _ _
  · have R := ((dot_family op (rot 1) (T 0)).sub op (dot_family op (rot 0) (T 1))).mul op Ui
    have W (i j) := (mixed i).mul op ((UniformJets.const 2).mul op (dot_family op Y (rot j)))
    change UniformJets 4 c.patch (fun n x => (s n).curvatureCoeff x)
    simpa only [OrbitSection.curvatureCoeff,div_eq_mul_inv,pow_two,_root_.mul_inv_rev] using
      R.sub op (((W 0 1).sub op (W 1 0)).mul op (Ui.mul op Ui))
end
end Ericksen.Phase
