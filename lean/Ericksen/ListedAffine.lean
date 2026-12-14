import Ericksen.Affine
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Ericksen.Local
noncomputable section
open Set Matrix

/-- Fix the family in the existential statement of listed, with exactly the
same two motions, density, regularity, and Cartesian extension data. -/
def listedFamily (c : Chart) (f : Family) : Prop :=
  ∃ (g h : Motion) (N T : Set V),
    IsOpen N ∧ c.base.coords ∈ N ∧ N ⊆ c.source ∧ IsConnected N ∧
    IsOpen T ∧ IsConnected T ∧ (∀ t ∈ T, f.regular t) ∧
    InjOn (fun t => g.act (f.source t)) T ∧
    (fun t => g.act (f.source t)) '' T ⊆ N ∧
    N ⊆ closure ((fun t => g.act (f.source t)) '' T) ∧
    ∀ t ∈ T, (c.place ⟨g.act (f.source t)⟩).coords = h.act (f.current t)

theorem listed_iff_exists_family (c : Chart) : listed c ↔ ∃ f, listedFamily c f := Iff.rfl

/-- Full sufficiency of the affine row, including arbitrary rigid frames
and a base point in the closure of the parametrized set. -/
theorem incompressible_of_listed_affine (c : Chart) (L : Mat) (b : V) (hL : L.det = 1)
    (w : listedFamily c (.affine L b hL)) : incompressible c := by
  obtain ⟨g,h,N,T,hN,hbase,hsource,_,_,_,_,_,hsub,hdense,hrow⟩ := w
  let M := h.Q * L * g.Q.transpose
  let b' := h.Q.mulVec b + h.offset - M.mulVec g.offset
  have matchRow (t : V) : M.mulVec (g.act t) + b' = h.act (L.mulVec t + b) := by
    simp only [Motion.act, mulVec_add, b', ← add_assoc]
    have cancel : M * g.Q = h.Q * L := by rw [show M = _ from rfl, Matrix.mul_assoc, g.orthogonal, mul_one]
    rw [mulVec_mulVec, cancel, ← mulVec_mulVec]
    abel
  have hEq : EqOn (fun x : V => (c.place ⟨x⟩).coords) (fun x => M.mulVec x + b') (g.act '' T) := by
    rintro y ⟨t,ht,rfl⟩
    exact (hrow t ht).trans (matchRow t).symm
  have hg : Continuous (fun x : V => M.mulVec x + b') :=
    (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have eqN := hEq.of_subset_closure (c.smooth.continuousOn.mono hsource) hg.continuousOn hsub hdense
  have grad := gradientOnAffine c M b' hN eqN hbase
  have pos := c.oriented _ c.hasBase
  rw [grad] at pos
  have ortho (m : Motion) : m.Q.det * m.Q.det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det m.orthogonal
  apply affineIncompressible c M b' _ ⟨N,hN,hbase,hsource,eqN⟩
  have sq : M.det * M.det = 1 := by
    simp only [M, det_mul, det_transpose, hL, mul_one]
    calc
      _ = (h.Q.det*h.Q.det)*(g.Q.det*g.Q.det) := by ring
      _ = 1 := by rw [ortho g, ortho h, one_mul]
  nlinarith

end
end Ericksen.Local
