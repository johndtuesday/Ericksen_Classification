import Ericksen.PolarHorizontalLine

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Multiplying the adjugate by a spectral projector reads the reciprocal
eigenvalue when the tensor has determinant one. Completeness recovers
every Cartesian entry, with no orientation choice or matrix inversion. -/
theorem reciprocal_dyad_entries (C : Mat) (P : Fin 3 → Mat) (d : V)
    (nz : ∀ i, d i ≠ 0) (vol : C.det = 1) (total : ∀ v : V, ∑ i,(P i).mulVec v = v)
    (spec : ∀ i v, (P i).mulVec (C.mulVec v) = d i • (P i).mulVec v) (a b : Fin 3) :
    C.adjugate a b = ∑ i, (d i)⁻¹ * P i a b := by
  let v : V := Pi.single b 1
  have id : C.mulVec (C.adjugate.mulVec v) = v := by
    rw [mulVec_mulVec,mul_adjugate,vol,one_smul,one_mulVec]
  have entry (i) : (P i).mulVec (C.adjugate.mulVec v) a = (d i)⁻¹ * P i a b := by
    have h := congrFun (spec i (C.adjugate.mulVec v)) a
    rw [id] at h
    have col : (P i).mulVec v a = P i a b := congrFun (mulVec_single_one (P i) b) a
    rw [col] at h
    change _ = d i * _ at h
    rw [h,←mul_assoc,inv_mul_cancel₀ (nz i),one_mul]
  have row := congrFun (total (C.adjugate.mulVec v)) a
  rw [Finset.sum_apply] at row
  calc
    _ = C.adjugate.mulVec v a := (congrFun (mulVec_single_one C.adjugate b) a).symm
    _ = _ := row.symm.trans (Finset.sum_congr rfl fun i _ => entry i)

/-- On the physical chart germ, the inverse strain is precisely the sum of
the three signed material dyads with the reciprocal spectral weights. -/
theorem pole_inverse_dyad_germ {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords, ∀ a b,
      (pullMetric (placed f.chart) x).adjugate a b =
        ∑ i,(d i)⁻¹ * (poleDirector f i x a * poleDirector f i x b) := by
  obtain ⟨N,op,hn,sub,vol⟩ := f.inc.1
  filter_upwards [op.mem_nhds hn,pole_material_spectral_germ f pos inj,pole_director_germ pos inj f] with x hx h u
  have df := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hx))).differentiableAt (by decide)
  change DifferentiableAt ℝ (placed f.chart) x at df
  have det : (pullMetric (placed f.chart) x).det = 1 := by
    have hdet : (chartJac (placed f.chart) x).det = 1 := by rw [chartJac_eq df]; exact vol x hx
    simp [pullMetric,det_mul,det_transpose,hdet]
  intro a b
  rw [reciprocal_dyad_entries _ _ d (fun i => (pos i).ne') det h.1 (fun i v => (h.2.2 i v).1)]
  exact Finset.sum_congr rfl fun j _ => by rw [u.2 j]; rfl

/-- Completeness of the physical director dyads is the Cartesian identity
matrix throughout the same marked neighborhood. -/
theorem pole_complete_dyad_germ {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords, ∀ a b, ∑ i,poleDirector f i x a * poleDirector f i x b = (1:Mat) a b := by
  filter_upwards [pole_material_spectral_germ f pos inj,pole_director_germ pos inj f] with x sp u a b
  have eq := congrFun (sp.1 (Pi.single b 1)) a
  rw [Finset.sum_apply] at eq
  simp only [mulVec_single_one,transpose_apply,u.2,vecMulVec_apply] at eq
  simpa [Pi.single_apply,one_apply,eq_comm] using eq

end
end Ericksen.Plane.Dilation
