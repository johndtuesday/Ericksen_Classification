import AppendixJ.OrderedMinor
import AppendixJ.ChartSpectrum

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} [I.IsPrime] [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ}

theorem descending_ruler (hs : 1 < s) (hu : 0 < u) (lo : u < 1) :
    SimpleRuler (s : ℂ) 1 (u : ℂ) := by
  have ps : 0 < s := by linarith
  exact ⟨by exact_mod_cast ps.ne',one_ne_zero,by exact_mod_cast hu.ne',
    by exact_mod_cast hs.ne',by exact_mod_cast lo.ne',by exact_mod_cast (lo.trans hs).ne⟩

variable (M : ComponentFields I B) (L : PolynomialFamily Z B) (sub : I ≤ Z)
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (C : CircuitReadings M ![(s : ℂ),1,(u : ℂ)])
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (T : OrderedMinor ((M.frame (descending_ruler hs hu lo) C).change true) u s)
include M L sub hs hu lo C co hx nx T

/-- One ordered determinant test on one prescribed pair of roots
suffices, even when the component has the opposite labeling. -/
theorem PolynomialFamily.ordered_incidence (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    CylinderReading x (B.map (eval x)) := by
  let sp := descending_ruler hs hu lo
  rcases L.alternatives sp sub M co with h|h
  · obtain ⟨zero,v,w,k,null,eq⟩ := h x hx nx
    have rate (i) : (B.map (eval x)).col i = (0 : Fin 3 → ℂ) i • jetEuler x := by
      rw [zero,Pi.zero_apply,zero_smul]; rfl
    have orb := M.frame_orbit sp C L sub hx rate
    have br : bracketHead x = (fun j => (k : ℂ) * centerHead v w j) := by
      rw [eq,← centerHead_eq]
      funext j
      simp only [bracketHead,scale,cylinderWeight,Fin.append_left,pow_one]
    rw [br] at orb
    have small := (M.frame sp C).decreasing_bound (M.frame_full sp C) T sp.ab null ⟨k,orb⟩
    exact ((not_le_of_gt large) small).elim
  · exact (h x hx nx).2

/-- The bound of J.S1 for a prime component with a selected family,
the original circuit readings, and the ordered and local row inputs.
No geometric law, incidence, or chart dimension is assumed. -/
theorem PolynomialFamily.dimension_from_rows
    (rows : (M.frame (descending_ruler hs hu lo) C).localRows) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  let sp := descending_ruler hs hu lo
  let F := M.frame sp C
  obtain ⟨m,a,b,nz,eq,rates⟩ := L.ordered_incidence M sub hs hu lo C co hx nx T large
  have orb := M.frame_orbit sp C L sub hx rates
  have head : bracketHead x = cylinderBrackets m a b := by
    rw [eq]
    funext j
    simp only [bracketHead,cylinderState,Fin.append_left]
  rw [head] at orb
  have pos : F.positive := by
    intro i
    fin_cases i
    · exact ⟨s,by linarith,rfl⟩
    · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
    · exact ⟨u,hu,rfl⟩
  exact (not_le_of_gt large) (F.cylinder_bound (M.frame_full sp C) pos rows nz orb)

end Ericksen.AppendixJ
