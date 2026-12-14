import Ericksen.KillingAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Ericksen.Frame
noncomputable section
open Local Matrix Set Submodule Module

/-- Two independent velocities killed by a nonzero covector span its
kernel in three Cartesian dimensions. -/
theorem velocity_plane_span (L : V →ₗ[ℝ] ℝ) (nz : L≠0) {u v : V} (hu : u≠0)
    (hv : ∀ t : ℝ,v≠t • u) (lu : L u=0) (lv : L v=0) {w : V} (lw : L w=0) :
    ∃ a b : ℝ,w=a • u+b • v := by
  have li : LinearIndependent ℝ ![u,v] := (LinearIndependent.pair_iff' hu).2 (fun t e => hv t e.symm)
  have pair : Set.range ![u,v]=({u,v}:Set V) := by
    exact Matrix.range_cons_cons_empty _ _ _
  have rank := finrank_span_eq_card li
  rw [pair,Fintype.card_fin] at rank
  have total := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have dimV : finrank ℝ V=3 := by change finrank ℝ (Fin 3 → ℝ)=3; simp
  rw [dimV] at total
  have le : span ℝ ({u,v}:Set V) ≤ LinearMap.ker L :=
    span_le.mpr (by
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact lu
      · exact lv)
  have eq := Submodule.eq_of_le_of_finrank_eq le (by omega)
  have mem : w∈span ℝ ({u,v}:Set V) := eq.symm ▸ (show w∈LinearMap.ker L from lw)
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp mem
  exact ⟨a,b,h.symm⟩

/-- A nonzero angular part has no nontrivial length-two nilpotent chain
in its adjoint action on the Euclidean Killing algebra. -/
theorem KillingData.double_commutator_zero (p q : KillingData) (rot : p.1≠0)
    (zero : p.commutator (p.commutator q)=0) : p.commutator q=0 := by
  have along {v : V} (h : crossProduct v p.1=0) : ∃ a : ℝ,v=a • p.1 := by
    by_contra! bad
    have ind := (LinearIndependent.pair_iff' rot).2 (fun a e => bad a e.symm)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr ind) (by rw [←cross_anticomm v p.1,h,neg_zero])
  have spin := congrArg Prod.fst zero
  change crossProduct (p.commutator q).1 p.1=0 at spin
  obtain ⟨a,ha⟩ := along spin
  have perp := dot_cross_self q.1 p.1
  change dotProduct p.1 (p.commutator q).1=0 at perp
  rw [ha,dotProduct_smul,smul_eq_mul] at perp
  have ra : dotProduct p.1 p.1≠0 := fun e => rot (dotProduct_self_eq_zero.mp e)
  have ks : (p.commutator q).1=0 := by rw [ha,(mul_eq_zero.mp perp).resolve_right ra,zero_smul]
  obtain ⟨c,hc⟩ := along (show crossProduct q.1 p.1=0 from ks)
  have trans := congrArg Prod.snd zero
  change crossProduct (p.commutator q).1 p.2-crossProduct p.1 (p.commutator q).2=0 at trans
  rw [ks,LinearMap.map_zero₂,zero_sub,neg_eq_zero] at trans
  obtain ⟨b,hb⟩ := along (show crossProduct (p.commutator q).2 p.1=0 by rw [←cross_anticomm p.1 _,trans,neg_zero])
  have orth : dotProduct p.1 (p.commutator q).2=0 := by
    change dotProduct p.1 (crossProduct q.1 p.2-crossProduct p.1 q.2)=0
    rw [hc,map_smul,LinearMap.smul_apply,dotProduct_sub,dotProduct_smul,dot_self_cross,dot_self_cross,smul_zero,sub_zero]
  rw [hb,dotProduct_smul,smul_eq_mul] at orth
  exact Prod.ext ks (by rw [hb,(mul_eq_zero.mp orth).resolve_right ra,zero_smul]; rfl)

/-- Once a bracket and its first angular iterate commute, its spin
vanishes. Both translations are then perpendicular to the given axis. -/
theorem KillingData.transverse_commutators (p q : KillingData) (rot : p.1≠0)
    (comm : (p.commutator q).commutator (p.commutator (p.commutator q))=0) (x : V) :
    let k := p.commutator q
    k.1=0 ∧ dotProduct p.1 (k.field x)=0 ∧ dotProduct p.1 ((p.commutator k).field x)=0 := by
  let k := p.commutator q
  have spin : crossProduct (crossProduct k.1 p.1) k.1=0 := congrArg Prod.fst comm
  have zero : crossProduct k.1 p.1=0 := by
    by_contra nz
    have kv : k.1≠0 := by intro e; apply nz; rw [e,LinearMap.map_zero₂]
    have dep : ∃ a : ℝ,crossProduct k.1 p.1=a • k.1 := by
      by_contra! bad
      have li := (LinearIndependent.pair_iff' kv).2 (fun a e => bad a e.symm)
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr li) (by rw [←cross_anticomm _ k.1,spin,neg_zero])
    obtain ⟨a,ha⟩ := dep
    have o := dot_self_cross k.1 p.1
    rw [ha,dotProduct_smul,smul_eq_mul] at o
    rw [ha,(mul_eq_zero.mp o).resolve_right (fun h => kv (dotProduct_self_eq_zero.mp h)),zero_smul] at nz
    exact nz rfl
  have ks : k.1=0 := by
    have orth : dotProduct p.1 k.1=0 := dot_cross_self q.1 p.1
    have prod := cross_dot_cross k.1 p.1 k.1 p.1
    rw [zero,dotProduct_zero,orth,dotProduct_comm k.1 p.1,orth,zero_mul,sub_zero] at prod
    exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp prod.symm).resolve_right (fun h => rot (dotProduct_self_eq_zero.mp h)))
  have parallel : ∃ a : ℝ,q.1=a • p.1 := by
    by_contra! bad
    have li := (LinearIndependent.pair_iff' rot).2 (fun a e => bad a e.symm)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr li) (by rw [←cross_anticomm q.1 p.1]; change -k.1=0; simp [ks])
  obtain ⟨a,ha⟩ := parallel
  refine ⟨ks,?_,?_⟩
  · change dotProduct p.1 (crossProduct k.1 x+k.2)=0
    rw [ks,LinearMap.map_zero₂,zero_add]
    change dotProduct p.1 (crossProduct q.1 p.2-crossProduct p.1 q.2)=0
    simp [ha,dotProduct_sub,dotProduct_smul,LinearMap.smul_apply,dot_self_cross]
  · change dotProduct p.1 (crossProduct (crossProduct k.1 p.1) x+
      (crossProduct k.1 p.2-crossProduct p.1 k.2))=0
    simp [ks,dotProduct_neg,dot_self_cross]

end
end Ericksen.Frame
