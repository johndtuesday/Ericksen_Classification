import Ericksen.FixedInvariantPencil
import Ericksen.PhysicalSpectralChannels
import Mathlib.Data.Fin.Tuple.Sort

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- For a positive-orientation placement the actual diagonal entries of
the spatial strain are positive. Isochoricity then gives their product
at the marked point, without assuming a volume condition on the tuple. -/
theorem marked_principal_values {c : Chart} (iso : isochoric c) {Q : Mat} {d : V}
    (orth : Q.transpose*Q=1) (eq : BlockStress.conjugate Q (spatialB c (placed c c.base.coords))=diagonal d) :
    (∀ i,0<d i) ∧ (∏ i,d i)=1 := by
  let x:=placed c c.base.coords
  let U:=Q.transpose
  obtain ⟨o,h⟩:=undo_principal_frame orth eq
  constructor
  · intro i
    let v : V:=basisVector i
    have nv : v≠0 := by intro h;simpa [v,basisVector] using congrFun h i
    have back : U.transpose.mulVec (U.mulVec v)=v := by rw [mulVec_mulVec];change (Q.transpose.transpose*Q.transpose).mulVec v=v;rw [o,one_mulVec]
    have nz : U.mulVec v≠0 := by intro h;rw [h,mulVec_zero] at back;exact nv back.symm
    apply physical_principal_value_positive (c.mapsTo _ c.hasBase) nz
    have read : (diagonal d).mulVec v=d i • v := by
      ext j;by_cases hj:j=i <;> simp [v,basisVector,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,hj]
    change (spatialB c (placed c c.base.coords)).mulVec (U.mulVec v)=_
    rw [h];change (U*diagonal d*U.transpose).mulVec (U.mulVec v)=_
    rw [←mulVec_mulVec,back,←mulVec_mulVec,read,mulVec_smul]
  · simpa only [zero_smul,sub_zero,←h,(spatial_isochoric_determinant iso).self_of_nhds]
      using (frame_pencil_det Q.transpose d o 0).symm

/-- A constant physical trace pair fixes one spectrum throughout a real
neighborhood of the mark. The principal bases at different points may
vary. The rank and multiplicities come from the marked symmetric strain. -/
theorem physical_fixed_spectrum_of_trace_pair {c : Chart} (iso : isochoric c) {Q : Mat} {d : V}
    (orth : Q.transpose*Q=1) (base : BlockStress.conjugate Q (spatialB c (placed c c.base.coords))=diagonal d)
    (fixed : ∀ᶠ y in 𝓝 (placed c c.base.coords),tracePair (spatialB c y)=tracePair (spatialB c (placed c c.base.coords))) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal d) := by
  have vol:=spatial_isochoric_determinant iso
  filter_upwards [fixed,vol] with y h v
  exact fixed_invariant_spectral_orbit (by simp [spatialB,transpose_mul]) orth base h (v.trans vol.self_of_nhds.symm)

/-- An injective marked spectrum can be relabeled in strictly descending
order by one permutation of the principal axes. -/
theorem decreasing_principal_order {d : V} (inj : Function.Injective d) :
    ∃ p : Equiv.Perm (Fin 3),d (p 2)<d (p 1) ∧ d (p 1)<d (p 0) := by
  let p:=Tuple.sort (fun i=>-d i)
  have anti {i j : Fin 3} (lt : i<j) : d (p j)<d (p i) := by
    have h : -(d (p i)) ≤ -(d (p j)):=Tuple.monotone_sort (fun i=>-d i) lt.le
    exact lt_of_le_of_ne (neg_le_neg_iff.mp h) (fun same=>lt.ne' (p.injective (inj same)))
  exact ⟨p,anti (by decide),anti (by decide)⟩

end
end Ericksen.Variable
