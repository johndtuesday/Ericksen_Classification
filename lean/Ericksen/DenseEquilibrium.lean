import Ericksen.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Matrix

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix

/-- Change only the marked material point of the given smooth local diffeomorphism. -/
def Chart.rebase (c : Chart) (p : V) (hp : p ∈ c.source) : Chart :=
  { c with base := ⟨p⟩, hasBase := hp }

/-- On a source neighborhood, every point of a relatively dense open subdomain
has the original per-energy pressure-germ property and unit Jacobian. -/
def denseRegularEquilibrium (c : Chart) : Prop :=
  ∃ N D : Set V, IsOpen N ∧ c.base.coords ∈ N ∧ N ⊆ c.source ∧ IsOpen D ∧
    D ⊆ N ∧ N ⊆ closure D ∧ ∀ x ∈ D, ∀ hsrc : x ∈ c.source,
      incompressible (c.rebase x hsrc)

private lemma jacobian_continuous (c : Chart) :
    ContinuousOn (fun x : V => jacobian c ⟨x⟩) c.source := by
  intro x hx
  have smooth := (c.smooth x hx).contDiffAt (c.openSource.mem_nhds hx)
  have entries : ContinuousAt (gradient c.place) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have column := (smooth.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := basisVector j))
    exact (continuous_apply i).continuousAt.comp column.continuousAt
  exact (continuous_id.matrix_det.continuousAt.comp entries).continuousWithinAt

/-- At every allowed Cartesian extension the Jacobian condition extends by density. -/
theorem isochoric_of_denseRegularEquilibrium (c : Chart) (h : denseRegularEquilibrium c) :
    isochoric c := by
  obtain ⟨N,D,hN,hbase,hsub,_,hDN,hcl,he⟩ := h
  have eqD : EqOn (fun x : V => jacobian c ⟨x⟩) (fun _ => 1) D := by
    intro x hx
    obtain ⟨_,_,hp,_,h⟩ := (he x hx (hsub (hDN hx))).1
    exact h _ hp
  exact ⟨N,hN,hbase,hsub,eqD.of_subset_closure ((jacobian_continuous c).mono hsub)
    continuousOn_const hDN hcl⟩

end
end Ericksen.Local
