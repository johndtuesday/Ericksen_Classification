import Ericksen.UniformPhysicalScrewTensor
import Ericksen.BidirectionalScrewEscape
import Ericksen.ScrewBasisOrientation
import Ericksen.CylinderSpectralRecovery
import Ericksen.MaterialRulerGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Phase Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- Every uncapped physical Gram matrix on a screw section has the original
squared stretches as ordered eigenvalues in an orthogonal material ruler. -/
theorem physical_screw_spectral_orbit {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s : Generator 0) (ss : s.spin≠0)
    {c : V} {δ : ℝ} (ctr : s.rotation (s.field c)=0) (pd : 0<δ)
    (rad : orbitRadiusSq s c f.chart.base.coords=δ^2) :
    ∃ Q : Mat,Q.transpose*Q=1 ∧ physicalScrewGram f s δ=BlockStress.conjugate Q (diagonal d) := by
  let A : Mat := (radiusRulers f 1 0).2.2.1
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords δ)
  have a : A*A.transpose=1 := (gram_unit_matrix _).mp (radius_ruler_mark f one_pos pos inj).2.1.2.2.1
  have b : D*D.transpose=1 := (physical_screw_basis_proper s ss ctr pd rad).1
  refine ⟨D*A.transpose,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc D.transpose D,
      mul_eq_one_comm.mp b,one_mul,a]
  · unfold physicalScrewGram
    rw [actual_ruler_directional_gram f one_pos pos inj]
    change rulerDirectionalGram d A D=_
    have pair (i j : Fin 3) : (D*A.transpose) i j=A.mulVec (D i) j := dotProduct_comm _ _
    ext i j
    rw [BlockStress.conjugate,mul_apply]
    simp only [mul_diagonal,transpose_apply,pair,rulerDirectionalGram]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- Outside a single target radius independent of axial position, the continuous
measured material tensor belongs to the actual ordered spectral orbit. -/
theorem screw_tail_spectral_orbit {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (ts : t.spin≠0)
    (axis : t.rotation (t.field q)=0) :
    ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 →
      ∃ Q : Mat,Q.transpose*Q=1 ∧ A.gramMap u=BlockStress.conjugate Q (diagonal d) := by
  obtain ⟨B,cap⟩ := target_radius_from_source_cap (r:=r) g pos s t ss ts axis A.center m 1
  refine ⟨B+1,fun u far => ?_⟩
  obtain ⟨h,mem⟩ := exterior_witness_exists g s t m A.sectionMap A.over A.physical u
  have large : 1<Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords) := by
    by_contra! small
    linarith [cap u h mem.1 mem.2.1 small]
  have nn : 0≤orbitRadiusSq s A.sourceCenter h.chart.base.coords := by
    unfold orbitRadiusSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [A.reads _ _ mem,max_eq_right large.le]
  exact physical_screw_spectral_orbit h pos inj s ss A.center (by linarith) (Real.sq_sqrt nn).symm

/-- The prescribed orthogonal spectral orbit is compact, so a uniform exterior
limit of true tensors in this orbit admits an orthogonal ordered eigenframe. -/
theorem closed_material_spectral_orbit (d : V) :
    IsClosed {C : Mat | ∃ Q : Mat,Q.transpose*Q=1 ∧ C=BlockStress.conjugate Q (diagonal d)} := by
  have ct : Continuous (fun Q : Mat => BlockStress.conjugate Q (diagonal d)) :=
    (continuous_id.mul continuous_const).mul (continuous_pi fun i=>continuous_pi fun j=>(continuous_apply i).comp (continuous_apply j))
  convert ((compact_gram_columns (fun _ => 1)).image ct).isClosed using 1
  ext C
  constructor
  · rintro ⟨Q,h,e⟩
    exact ⟨Q,(gram_unit_matrix _).mpr (mul_eq_one_comm.mp h),e.symm⟩
  · rintro ⟨Q,h,e⟩
    exact ⟨Q,mul_eq_one_comm.mp ((gram_unit_matrix _).mp h),e.symm⟩

/-- A limiting tensor on an exterior half-plane inherits an ordered
orthogonal eigenframe from the eventual physical spectral factorization. -/
theorem uniform_spectral_limit_frame {d : V} {r : ℝ} (C : Domain r → Mat) (M : Mat)
    (orbit : ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 →
      ∃ Q : Mat,Q.transpose*Q=1 ∧ C u=BlockStress.conjugate Q (diagonal d))
    (conv : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → dist (C u) M<ε) :
    ∃ Q : Mat,Q.transpose*Q=1 ∧ M=BlockStress.conjugate Q (diagonal d) := by
  let p : ℕ → Domain r := fun n=>⟨![r+1+(n:ℝ),0],by change r<r+1+(n:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have far : Tendsto (fun n=>(p n).val 0) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨B,on⟩ := orbit
  have cv : Tendsto (fun n=>C (p n)) atTop (𝓝 M) := by
    refine Metric.tendsto_nhds.mpr fun ε pe => ?_
    obtain ⟨R,near⟩ := conv ε pe
    exact (far.eventually_ge_atTop R).mono fun n hn => near _ hn
  exact (closed_material_spectral_orbit d).mem_of_tendsto cv ((far.eventually_ge_atTop B).mono fun n hn=>on _ hn)

end
end Ericksen.Plane.CylinderModes
