import Ericksen.PlaneMetricJets
import Ericksen.TiltKilling

namespace Ericksen.Repeated
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking one coordinate derivative uses one order of local regularity. -/
theorem normal_pd_regular {f : V → E} {z : V} {k : ℕ} (s : ContDiffAt ℝ (k+1 : ℕ) f z) (i : Fin 3) :
    ContDiffAt ℝ k (pd i f) z :=
  (s.fderiv_right (m:=k) (by simp)).clm_apply contDiffAt_const

/-- Coordinate mixed derivatives commute at a C² point. -/
theorem normal_pd_commute {f : V → E} {z : V} (s : ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    pd i (pd j f) z = pd j (pd i f) z := by
  have reg := (s.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have read (a b : Fin 3) : pd a (pd b f) z = fderiv ℝ (fderiv ℝ f) z (basisVector a) (basisVector b) := by
    unfold pd
    rw [fderiv_clm_apply reg (differentiableAt_const _)]
    simp
  rw [read, read]
  exact s.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Product rule for Cartesian scalar readings on a coordinate line. -/
theorem normal_pd_dot {A B : V → V} {z : V} (da : DifferentiableAt ℝ A z)
    (db : DifferentiableAt ℝ B z) (i : Fin 3) :
    pd i (fun x => dot (A x) (B x)) z = dot (pd i A z) (B z) + dot (A z) (pd i B z) :=
  Tilt.dot_derivative (fun _ => basisVector i) A B da db

/-- Product rule for the normal velocity, with vector and scalar coefficients. -/
theorem normal_pd_smul {a : V → ℝ} {B : V → E} {z : V} (da : DifferentiableAt ℝ a z)
    (db : DifferentiableAt ℝ B z) (i : Fin 3) :
    pd i (fun x => a x • B x) z = pd i a z • B z + a z • pd i B z := by
  unfold pd
  rw [(da.hasFDerivAt.smul db.hasFDerivAt).fderiv]
  simp [add_comm]

/-- Differentiating the common leaf Gram determines the tangential projections
of all second coordinate derivatives in either development. -/
theorem normal_first_kind {X : V → V} {z : V} (s : ContDiffAt ℝ 2 X z) (i j k : Fin 3) :
    2*dot (pd i (pd j X) z) (pd k X z) =
      pd i (metricEntry X j k) z + pd j (metricEntry X i k) z - pd k (metricEntry X i j) z := by
  have diff (a : Fin 3) := (normal_pd_regular (k:=1) s a).differentiableAt (by decide)
  change _ = pd i (fun x => dot (pd j X x) (pd k X x)) z + _ - _
  rw [normal_pd_dot (diff j) (diff k)]
  change _ = _ + pd j (fun x => dot (pd i X x) (pd k X x)) z - pd k (fun x => dot (pd i X x) (pd j X x)) z
  rw [normal_pd_dot (diff i) (diff k),normal_pd_dot (diff i) (diff j)]
  simp only [normal_pd_commute s j i,normal_pd_commute s k i,normal_pd_commute s k j,dot,mul_comm]
  ring

/-- The coordinate normal, positive lapse, and orthogonality identities on a neighborhood. -/
def normalChart (X N : V → V) (L : V → ℝ) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z, 0 < L y ∧ dot (N y) (N y)=1 ∧ pd 0 X y=L y • N y ∧
    ∀ i : Fin 3, i ≠ 0 → dot (N y) (pd i X y)=0

/-- Normalize the actual transverse velocity to obtain the normal and its C² regularity. -/
theorem normal_chart_of_gram {X : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 3 X z) (sl : ContDiffAt ℝ 2 L z)
    (g : ∀ᶠ y in 𝓝 z, 0<L y ∧ dot (pd 0 X y) (pd 0 X y)=(L y)^2 ∧
      ∀ i : Fin 3, i≠0 → dot (pd 0 X y) (pd i X y)=0) :
    ∃ N : V → V, ContDiffAt ℝ 2 N z ∧ normalChart X N L z := by
  refine ⟨fun y=>(L y)⁻¹ • pd 0 X y, (sl.inv g.self_of_nhds.1.ne').smul (normal_pd_regular (k:=2) sx 0), ?_⟩
  filter_upwards [g] with y h
  refine ⟨h.1, ?_, ?_, ?_⟩
  · change dotProduct _ _ = _
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,show dotProduct (pd 0 X y) (pd 0 X y)=_ from h.2.1]
    field_simp [h.1.ne'] <;> ring
  · simp [smul_smul,h.1.ne']
  · intro i hi
    change dotProduct _ _=0
    rw [smul_dotProduct,show dotProduct (pd 0 X y) (pd i X y)=0 from h.2.2 i hi,smul_zero]

end
end Ericksen.Repeated
