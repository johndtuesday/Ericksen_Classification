import Ericksen.ExactPhaseEnergy

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- Recover an ordered orthogonal diagonalization of the material Gram
from the spatial characteristic pencil and a simple prescribed spectrum. -/
theorem material_frame_of_pencil {L : Mat} {d : V} (nz : L.det≠0) (inj : Function.Injective d)
    (pencil : ∀ μ : ℝ,(L*L.transpose-μ • (1:Mat)).det=∏ i,(d i-μ)) :
    ∃ Q : Mat,Q.transpose*Q=1 ∧ L.transpose*L=BlockStress.conjugate Q (diagonal d) := by
  classical
  let C := L.transpose*L
  have herm : C.IsHermitian := by
    change C.conjTranspose=C; simp [C,Matrix.conjTranspose_eq_transpose_of_trivial,transpose_mul]
  let U : Mat := herm.eigenvectorUnitary
  have orth : U.transpose*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.star_mul_self_of_mem herm.eigenvectorUnitary.2
  have spec : C=BlockStress.conjugate U (diagonal herm.eigenvalues) := by
    simpa [U,BlockStress.conjugate,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using herm.spectral_theorem
  have root (i : Fin 3) : ∃ j,herm.eigenvalues j=d i := by
    have eq := frame_pencil_det U herm.eigenvalues orth (d i)
    rw [←spec] at eq
    change (L.transpose*L-d i • (1:Mat)).det=_ at eq
    rw [material_spatial_pencil L _ nz,pencil] at eq
    have z : (∏ j,(d j-d i))=0 := Finset.prod_eq_zero (f:=fun j => d j-d i) (Finset.mem_univ i) (sub_self _)
    obtain ⟨j,_,same⟩ := Finset.prod_eq_zero_iff.mp (eq.symm.trans z)
    exact ⟨j,sub_eq_zero.mp same⟩
  choose f hf using root
  have fi : Function.Injective f := fun i j eq => inj (by rw [←hf i,←hf j,eq])
  let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi)
  let Q : Mat := fun i j => U i (σ j)
  refine ⟨Q,?_,?_⟩
  · ext i j
    have h := congrArg (fun M : Mat => M (σ i) (σ j)) orth
    simpa [Q,mul_apply,one_apply,σ.injective.eq_iff] using h
  · rw [show L.transpose*L=C from rfl,spec]
    ext i j
    change (∑ k,(U*diagonal herm.eigenvalues) i k*U j k)=∑ k,(Q*diagonal d) i k*Q j k
    simp only [mul_diagonal,Q]
    exact (σ.sum_comp (fun k => U i k*herm.eigenvalues k*U j k)).symm.trans
      (Finset.sum_congr rfl fun k _ => by change _*herm.eigenvalues (f k)*_=_; rw [hf])

/-- A signed area reading of r is exactly unit determinant of the full
orthonormal polar gradient at positive radius. -/
theorem rotation_det_of_area {R Z ψ : P → ℝ} {κ : ℝ} (v : ℝ) {y : P}
    (hr : 0<y 0) (area : areaReading R Z κ y=y 0) :
    (unitMeridianGradient R Z ψ κ v y).det=1 := by
  simp [unitMeridianGradient,det_fin_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  unfold areaReading at area
  field_simp [hr.ne']; linear_combination area

/-- For an actual marked chart and a specified analytic two-rotation
development, the required material eigenframe exists pointwise on the
entire positive half-plane. Every ordered frame there gives the exact
energy whenever the phase differential is nonzero. -/
theorem developed_phase_energy {d : V} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (lo : d 0<d 1) (hi : d 1<d 2) (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (y : P) (hy : 0<y 0) :
    let L := unitMeridianGradient R Z ψ (v/w) v y
    (∃ Q : Mat,Q.transpose*Q=1 ∧ L.transpose*L=BlockStress.conjugate Q (diagonal d)) ∧
    (∀ Q : Mat,Q.transpose*Q=1 → L.transpose*L=BlockStress.conjugate Q (diagonal d) →
      (fun i => partial₂ i ψ y)≠(0:P) → phaseEnergyReading R Z ψ y v Q d) := by
  have fixed : ∀ᶠ x in 𝓝 s.point,(spatialB s.chart x).trace=(diagonal d).trace := by
    filter_upwards [s.frame] with x f
    rw [f.2.2.1]; exact OrbitPair.trace_orthogonal _ _ f.2.1
  have read := global_readings_of_chart_germ hr mark s.inc.1 rr rz rp agree fixed
  have rad := radius_positive_of_mark (x:=radiusHeight q) hr pos rr.continuousOn (fun y hy => (read y hy).1)
  have vol := rotation_det_of_area (ψ:=ψ) v hy (read y hy).1
  have inj : Function.Injective d := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j; fin_cases j <;> first | exact lo | exact hi
  refine ⟨material_frame_of_pencil (vol ▸ one_ne_zero) inj (global_rotation_pencil s hr mark rr rz rp agree y hy),?_⟩
  intro Q orth spec grad
  exact exact_rotation_phase_energy hy (rad y hy) (div_ne_zero hv hw) hv lo hi vol orth spec grad

end
end Ericksen.Plane.Meridian
