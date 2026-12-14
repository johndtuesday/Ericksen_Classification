import Ericksen.PolarBoundedFrameConnection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Expanding the axial unit vector in the three signed principal lines
recovers the axial component of any vector as three frame projections. -/
theorem pole_expand_axial_component (A : Mat) (ort : gram A (fun _=>1)) (v : V) :
    v 2=∑ k,A k 2*dot (A k) v := by
  have eq:=(gram_unit_matrix A).mp ort
  have act:=congrArg (fun M : Mat=>M.mulVec v 2) (mul_eq_one_comm.mp eq)
  change (A.transpose*A).mulVec v 2=(1:Mat).mulVec v 2 at act
  rw [←mulVec_mulVec,one_mulVec] at act
  exact act.symm

/-- Every derivative of the axial component stays bounded although the
full transverse gradient of the complementary frame can grow as inverse radius. -/
theorem pole_director_axial_component_bound {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : BasedFrame d} {i r K C} (pr : 0≤r) (pK : 0≤K) (pC : 0≤C)
    (D : PoleDirectorDerivativeData f i r K)
    (small : ∀ k,k≠i → |poleDirector f k f.chart.base.coords 2|≤C*r) (b j : Fin 3) :
    |fderiv ℝ (poleDirector f b) f.chart.base.coords (basisVector j) 2|≤3*(3*K+C*(3*K)) := by
  let p:=f.chart.base.coords
  let A:=fun k=>poleDirector f k p
  let v:=fderiv ℝ (poleDirector f b) p (basisVector j)
  have raw (k) : r*|dot (A k) v|≤3*K:=by
    have est:=pole_dot_component_bound (A k) (r • v) (D.unit k) (fun a=>by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg pr];exact D.raw b j a)
    change |dotProduct (A k) (r • v)|≤_ at est
    simpa only [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg pr] using est
  have aligned : |dot (A i) v|≤3*K:=by
    have skew:=pole_director_connection_skew pos inj f i b (basisVector j)
    let u:=fderiv ℝ (poleDirector f i) p (basisVector j)
    change dotProduct u (A b)+dotProduct (A i) v=0 at skew
    rw [dotProduct_comm u] at skew
    change |dotProduct (A i) v|≤_
    rw [eq_neg_of_add_eq_zero_right skew,abs_neg]
    exact pole_dot_component_bound _ _ (D.unit b) (D.selected j)
  have term (k) : |A k 2*dot (A k) v|≤3*K+C*(3*K):=by
    rw [abs_mul];by_cases eq : k=i
    · subst k
      exact (mul_le_mul_of_nonneg_right (D.unit i 2) (abs_nonneg _)).trans
        (by rw [one_mul];exact aligned.trans (le_add_of_nonneg_right (by positivity)))
    · calc
        _ ≤ C*r*|dot (A k) v|:=mul_le_mul_of_nonneg_right (small k eq) (abs_nonneg _)
        _ ≤ C*(3*K):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (raw k) pC
        _ ≤ _:=le_add_of_nonneg_left (by positivity)
  change |v 2|≤_
  rw [pole_expand_axial_component A (pole_director_germ pos inj f).self_of_nhds.1 v]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _=>term k).trans (by simp;linarith))

end
end Ericksen.Plane.Dilation
