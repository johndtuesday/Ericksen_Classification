import AppendixJ.CircuitFromCoframe
import AppendixJ.ConeFromRows

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
include H hs hu lo co q large

theorem InvariantData.circuit :
    CircuitReadings (H.fields q) ![(s : ℂ),1,(u : ℂ)] :=
  (H.fields q).from_coframe q.1.1 (positive_puncture q.1.1 (lt_trans (by norm_num) large))
    (fun x hx => co x (zeroLocus_anti_mono q.1.2 hx)) (descending_ruler hs hu lo)

noncomputable def InvariantData.frameOn (H : InvariantData W B)
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    LabelFrame (P ⧸ I) :=
  (H.fields q).frame (descending_ruler hs hu lo) (H.circuit hs hu lo co q large)

theorem InvariantData.full_frame : (H.frameOn hs hu lo co q large).full :=
  (H.fields q).frame_full (descending_ruler hs hu lo) (H.circuit hs hu lo co q large)

variable (T : OrderedMinor ((H.frameOn hs hu lo co q large).change true) u s)
include T

/-- Cylinder incidence precedes every test at a mixing angle. The point,
the minimal family and all three constant ranks are conclusions. -/
theorem InvariantData.incidence :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x (B.map (eval x)) := by
  letI := q.1.1
  obtain ⟨Z,le,m⟩ := H.select q (lt_trans (by norm_num) large)
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q le m
  obtain ⟨x,hx,nx⟩ := m.meets
  exact ⟨x,zeroLocus_anti_mono le hx,nx,L.ordered_incidence (H.fields q) le hs hu lo
    (H.circuit hs hu lo co q large) (fun y hy => co y (zeroLocus_anti_mono (q.1.2.trans le) hy))
    hx nx T large⟩

theorem InvariantData.exclude
    (rows : (H.frameOn hs hu lo co q large).localRows) : False := by
  letI := q.1.1
  obtain ⟨Z,le,m⟩ := H.select q (lt_trans (by norm_num) large)
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q le m
  obtain ⟨x,hx,nx⟩ := m.meets
  exact (not_le_of_gt large) (L.dimension_from_rows (H.fields q) le hs hu lo
    (H.circuit hs hu lo co q large) (fun y hy => co y (zeroLocus_anti_mono (q.1.2.trans le) hy))
    hx nx T rows)

omit T q large in
/-- The two remaining component tests are the ordered center minor
and the local equations in the six chart presentations. -/
theorem cone_dimension_from_coframe
    (tests : ∀ I : Ideal P, ∀ q : I ∈ W.minimalPrimes,
      ∀ large : 3 < Algebra.trdeg ℂ (P ⧸ I),
        let F := H.frameOn hs hu lo co q large
        Nonempty (OrderedMinor (F.change true) u s) ∧ F.localRows) :
    Algebra.trdeg ℂ (P ⧸ W) ≤ 3 := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  obtain ⟨⟨center⟩,rows⟩ := tests I q large
  exact H.exclude hs hu lo co q large center rows

end Ericksen.AppendixJ
