import AppendixJ.JetComponents
import AppendixJ.ConeFromCoframe
import AppendixJ.JetStill

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 210000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (ids : identities u s) (tests : finiteTests)
include H hs hu lo co ids tests

/-- A putative large component supplies a generating frame on a ray.
One determinant calculation in increasing order excludes a constant
state. At the resulting cylinder the 700 ambient equations suffice
to pass to a component of the finite system. -/
theorem finite_component (q : I ∈ W.minimalPrimes) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  letI := q.1.1
  obtain ⟨Z,le,m⟩ := H.select q (lt_trans (by norm_num) large)
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q le m
  obtain ⟨x,hx,nx⟩ := m.meets
  let M := H.fields q
  let C := H.circuit hs hu lo co q large
  let sp := descending_ruler hs hu lo
  let F := M.frame sp C
  have d : (F.change true).d = ascending u s := by funext i; fin_cases i <;> rfl
  obtain ⟨T⟩ := ordered _ d hu lo hs (select_center hs ids)
  obtain ⟨k,a,b,nz,eq,rates⟩ := L.ordered_incidence M le hs hu lo C
    (fun y hy => co y (zeroLocus_anti_mono (q.1.2.trans le) hy)) hx nx T large
  have orb := M.frame_orbit sp C L le hx rates
  have head : bracketHead x = cylinderBrackets k a b := by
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
  exact (not_le_of_gt large) (cylinder_bound F (M.frame_full sp C) pos tests nz orb)

/-- Both remaining inputs are stated on explicit polynomial systems.
Neither is quantified over invariant cones or differential frames. -/
theorem finite_dimension : Algebra.trdeg ℂ (P ⧸ W) ≤ 3 :=
  trdeg_from_minimal W (fun _ => finite_component H hs hu lo co ids tests)

end Ericksen.AppendixJ.Jet
