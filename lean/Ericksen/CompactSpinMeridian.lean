import Ericksen.PrescribedSpinMarks

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- A single bracket bound applies to all normalized physical readings with
these Cartesian spins and slopes. The quarter-circle estimate is applied on
one target annulus and the spectral lower bound converts back to source radius. -/
theorem prescribed_spin_bracket_bound {d S T : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : S≠0) (nt : T≠0) (k l : ℝ) :
    ∃ M : ℝ,0<M ∧ ∀ x∈prescribedSpinMarks d S T k l,‖brackets (meridianBlocks x).1‖≤M := by
  let L := Finset.univ.inf' Finset.univ_nonempty d
  have pl : 0<L := (Finset.lt_inf'_iff _).mpr fun i _ => pos i
  have positive (v : V) (ne : v≠0) : 0<dot v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => ne (dotProduct_self_eq_zero.mp e.symm))
  let ρ := Real.sqrt (L*dot S S/dot T T)
  have pd := positive T nt
  have val := div_pos (mul_pos pl (positive S ns)) pd
  have pr : 0<ρ := Real.sqrt_pos.mpr val
  have spec : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  let iso := fixed_spectrum_isolated_brackets d spec
  obtain ⟨B,pB,cap⟩ := angular_closed_circle_bound d iso pos inj (pureCircleGeometry S T nt k l)
  refine ⟨B/ρ,div_pos pB pr,?_⟩
  intro x hx
  obtain ⟨w,ss,ts,read,one⟩ := prescribed_spin_limit_unit pos inj (subset_closure hx)
  obtain ⟨a,sa⟩ := pure_rotation_has_center w.material w.material_nonzero w.material_pure
  obtain ⟨b,tb⟩ := pure_rotation_has_center w.spatial w.spatial_nonzero w.spatial_pure
  let f := shiftedFrame w.frame a b
  obtain ⟨m,lower⟩ := unit_mark_target_radius pos w one ss ts sa tb
  obtain ⟨match_,forward,reverse,_,br⟩ := centered_pair_frame w.frame w.material w.spatial a b sa tb w.matched
  rw [ss,ts] at match_
  rw [ss] at forward; rw [ts] at reverse
  obtain ⟨circle,reading⟩ := based_pure_circle_reading pos inj iso S T nt k l f m match_
    (forward.trans w.forward) (reverse.trans w.reverse)
  have ld : ρ≤m.radius := (sq_le_sq₀ pr.le m.positive.le).mp (by
    rw [show ρ^2=L*dot S S/dot T T from Real.sq_sqrt val.le]
    exact (div_le_iff₀ pd).mpr (by simpa only [mul_comm] using lower))
  have bound := (cap circle 0).le
  rw [reading,br] at bound
  have dil : dilation 1 w.frame.state=w.frame.state := by ext i; simp [dilation]
  have st : (meridianBlocks x).1=w.frame.state := by
    ext i; simp only [meridianBlocks,←read,fixedMarkState,normMark,Sum.elim_inl,one,dil]
  rw [st]
  apply (le_div_iff₀ pr).mpr
  calc ‖brackets w.frame.state‖*ρ ≤ ‖brackets w.frame.state‖*m.radius := mul_le_mul_of_nonneg_left ld (norm_nonneg _)
       _ = m.radius*‖brackets w.frame.state‖ := mul_comm ..
       _ ≤ B := bound

/-- The normalized actual locus at fixed Cartesian spins and physical force slopes is compact. -/
theorem prescribed_spin_compact {d S T : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : S≠0) (nt : T≠0) (k l : ℝ) : IsCompact (prescribedSpinMarks d S T k l) := by
  obtain ⟨_,_,bd⟩ := prescribed_spin_bracket_bound pos inj ns nt k l
  have c := compact_trap_of_bracket_bound pos inj prescribed_spin_actual bd
  rwa [(prescribed_spin_closed pos inj).closure_eq] at c

end
end Ericksen.Plane.CylinderModes
