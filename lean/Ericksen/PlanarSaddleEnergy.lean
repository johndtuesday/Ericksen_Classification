import Ericksen.DirectorAngularDivergence
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
local notation "D" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- A coercive quadratic energy for a planar linear field of negative trace
and nonnegative determinant, including the rank-one boundary. -/
def planarOrbitEnergy (L : M) (z : D) : ℝ :=
  ∑ i, (2*L.det*(z i)^2 + (L.mulVec z i)^2 + (L.mulVec z i-L.trace*z i)^2)

/-- For each coordinate, twice the energy bounds its square times the squared trace. -/
theorem planar_energy_coercive (L : M) (d : 0≤L.det) (z : D) (i : Fin 2) :
    L.trace^2*(z i)^2 ≤ 2*planarOrbitEnergy L z := by
  let u:=L.mulVec z
  have h (j : Fin 2) : 0≤2*L.det*(z j)^2 := by positivity
  simp only [planarOrbitEnergy,Fin.sum_univ_two]
  change _≤2*(2*L.det*(z 0)^2+(u 0)^2+(u 0-L.trace*z 0)^2+
    (2*L.det*(z 1)^2+(u 1)^2+(u 1-L.trace*z 1)^2))
  have cases : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases cases with rfl | rfl <;>
    nlinarith [sq_nonneg (2*u 0-L.trace*z 0),sq_nonneg (2*u 1-L.trace*z 1),
      sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 0-L.trace*z 0),sq_nonneg (u 1-L.trace*z 1),h 0,h 1]

/-- Cayley–Hamilton in the two physical coordinate readings. -/
theorem planar_velocity_acceleration (L : M) (z : D) :
    L.mulVec (L.mulVec z)=L.trace • L.mulVec z-L.det • z := by
  ext i;fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,trace,det_fin_two] <;> ring

/-- Along the linear evolution the derivative of the quadratic energy is
twice the trace times the sum of squared speed and determinant-weighted position. -/
theorem planar_energy_rate (L : M) {z : ℝ → D} {s : ℝ} (dz : HasDerivAt z (L.mulVec (z s)) s) :
    HasDerivAt (fun t=>planarOrbitEnergy L (z t))
      (2*L.trace*∑ i, ((L.mulVec (z s) i)^2+L.det*(z s i)^2)) s := by
  let A := L.mulVecLin.toContinuousLinearMap
  let u := fun t=>L.mulVec (z t)
  have du : HasDerivAt u (L.trace • u s-L.det • z s) s := by
    rw [← planar_velocity_acceleration]; exact A.hasFDerivAt.comp_hasDerivAt s dz
  have term (i : Fin 2) := by
    let v := (hasDerivAt_pi.mp dz) i
    let w := (hasDerivAt_pi.mp du) i
    exact (((v.pow 2).const_mul (2*L.det)).add (w.pow 2)).add ((w.sub (v.const_mul L.trace)).pow 2)
  convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>term i) using 1
  simp [u,Fin.sum_univ_two,Pi.sub_apply,Pi.smul_apply];ring

/-- The forward orbit of any planar matrix is defined by its real linear exponential. -/
def planarLinearOrbit (L : M) (z : D) (s : ℝ) : D :=
  NormedSpace.exp ℝ (s • L.mulVecLin.toContinuousLinearMap) z

/-- The orbit starts at its specified point and differentiates to the specified velocity. -/
theorem planar_orbit_initial_rate (L : M) (z : D) :
    planarLinearOrbit L z 0=z ∧ ∀ s, HasDerivAt (planarLinearOrbit L z)
      (L.mulVec (planarLinearOrbit L z s)) s := by
  refine ⟨by simp [planarLinearOrbit,NormedSpace.exp_zero],fun s=>?_⟩
  exact (ContinuousLinearMap.apply ℝ D z).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const' L.mulVecLin.toContinuousLinearMap s)

/-- Every forward orbit is contained in one compact ball when the trace is
negative and the determinant is nonnegative, even when the determinant vanishes. -/
theorem planar_forward_orbit_bounded (L : M) (tr : L.trace<0) (det : 0≤L.det) (z : D) :
    ∃ R : ℝ, 0≤R ∧ ∀ s : ℝ, 0≤s → planarLinearOrbit L z s ∈ Metric.closedBall 0 R := by
  obtain ⟨start,vel⟩:=planar_orbit_initial_rate L z
  let q:=fun s=>planarOrbitEnergy L (planarLinearOrbit L z s)
  have dq s:=planar_energy_rate L (vel s)
  have dec : Antitone q:=antitone_of_deriv_nonpos (fun s=>(dq s).differentiableAt) (fun s=>by
    rw [(dq s).deriv];apply mul_nonpos_of_nonpos_of_nonneg (by linarith only [tr])
    exact Finset.sum_nonneg (fun i _=>by positivity))
  have nz : 0<L.trace^2:=sq_pos_of_ne_zero tr.ne
  let B:=2*planarOrbitEnergy L z/L.trace^2
  have bpos : 0≤B := (sq_nonneg (z 0)).trans ((le_div_iff₀ nz).mpr (by
    simpa [mul_comm] using planar_energy_coercive L det z 0))
  refine ⟨B+1,by linarith,fun s hs=>?_⟩
  have le:=dec hs;change planarOrbitEnergy L (planarLinearOrbit L z s)≤_ at le
  change _≤planarOrbitEnergy L (planarLinearOrbit L z 0) at le;rw [start] at le
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by linarith : 0≤B+1)]
  intro i
  have bound : (planarLinearOrbit L z s i)^2 ≤ B := (le_div_iff₀ nz).mpr (by
    have co:=planar_energy_coercive L det (planarLinearOrbit L z s) i
    linarith only [le,show (planarLinearOrbit L z s i)^2*L.trace^2≤_ from (mul_comm ..).trans_le co])
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (planarLinearOrbit L z s i),sq_nonneg (|planarLinearOrbit L z s i|-1)]

end
end Ericksen.Plane.Dilation
