import Ericksen.ParametricEquilibrium

namespace Ericksen.Local
noncomputable section
open Filter Topology BlockStress

/-- Squared spherical radius in the Cartesian metric. -/
def sphereRadiusSq (y : V) := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

/-- Isotropic tangential stress plus a radial rank-one term. -/
def sphericalStress (t d : ℝ → ℝ) (y : V) : Mat := fun i j =>
  t (sphereRadiusSq y) * (if i = j then 1 else 0) + d (sphereRadiusSq y) * y i * y j

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
private def radialLinear (y : V) : V →L[ℝ] ℝ :=
  (2*y 0) • pr 0 + (2*y 1) • pr 1 + (2*y 2) • pr 2

private lemma radiusDerivative (y : V) : HasFDerivAt sphereRadiusSq (radialLinear y) y := by
  have co (i : Fin 3) : HasFDerivAt (fun q : V => q i ^ 2) ((2*y i) • pr i) y := by
    simpa using (hasDerivAt_pow 2 (y i)).comp_hasFDerivAt y (pr i).hasFDerivAt
  exact ((co 0).add (co 1)).add (co 2)

private lemma radiusBasis (y : V) (i : Fin 3) : radialLinear y (basisVector i) = 2*y i := by
  fin_cases i <;> simp [radialLinear,pr,basisVector]

private lemma profileD (f : ℝ → ℝ) (y : V) (hf : DifferentiableAt ℝ f (sphereRadiusSq y)) :
    HasFDerivAt (fun q => f (sphereRadiusSq q)) (deriv f (sphereRadiusSq y) • radialLinear y) y :=
  hf.hasDerivAt.comp_hasFDerivAt y (radiusDerivative y)

private lemma entryD (t d : ℝ → ℝ) (y : V) (ht : DifferentiableAt ℝ t (sphereRadiusSq y))
    (hd : DifferentiableAt ℝ d (sphereRadiusSq y)) (i j : Fin 3) :
    HasFDerivAt (fun q => sphericalStress t d q i j)
      ((if i = j then (1:ℝ) else 0) • (deriv t (sphereRadiusSq y) • radialLinear y) +
        ((d (sphereRadiusSq y) * y i) • pr j +
        y j • (d (sphereRadiusSq y) • pr i + y i • (deriv d (sphereRadiusSq y) • radialLinear y)))) y :=
  ((profileD t y ht).mul_const (if i = j then (1:ℝ) else 0)).add
    (((profileD d y hd).mul (pr i).hasFDerivAt).mul (pr j).hasFDerivAt)

/-- Divergence in three Cartesian dimensions, including the derivative of the
radial direction field. The formula is regular wherever the profiles are. -/
theorem sphericalStress_divergence (t d : ℝ → ℝ) (y : V)
    (ht : DifferentiableAt ℝ t (sphereRadiusSq y)) (hd : DifferentiableAt ℝ d (sphereRadiusSq y)) :
    divergence (sphericalStress t d) y =
      (2*deriv t (sphereRadiusSq y) + 2*sphereRadiusSq y*deriv d (sphereRadiusSq y) +
        4*d (sphereRadiusSq y)) • y := by
  funext i
  fin_cases i <;>
    simp [divergence,Fin.sum_univ_three,(entryD _ _ _ ht hd _ _).fderiv,
      radiusBasis,pr,basisVector,Pi.smul_apply,smul_eq_mul,sphereRadiusSq] <;> ring

/-- A spherical tensor has pressure t(u) + u*d(u) + an antiderivative of d at u,
where u is squared Cartesian distance. The primitive is local to the law. -/
theorem sphericalStress_pressure (t d : ℝ → ℝ) (x : V)
    (profiles : ∀ᶠ u in 𝓝 (sphereRadiusSq x),
      DifferentiableAt ℝ t u ∧ DifferentiableAt ℝ d u) : HasPressure (sphericalStress t d) x := by
  have uc := (radiusDerivative x).continuousAt
  constructor
  · filter_upwards [uc profiles] with y hy
    intro i
    exact differentiableAt_pi.mpr (fun j => (entryD _ _ _ hy.1 hy.2 i j).differentiableAt)
  · obtain ⟨P,hP⟩ := primitiveNear d (sphereRadiusSq x) (profiles.mono fun _ h => h.2.continuousAt)
    let p := fun u => t u + u*d u + P u
    refine ⟨fun y => p (sphereRadiusSq y),?_⟩
    filter_upwards [uc profiles,uc hP] with y hy hp
    have h := ((hy.1.hasDerivAt.add ((hasDerivAt_id _).mul hy.2.hasDerivAt)).add hp).comp_hasFDerivAt y (radiusDerivative y)
    refine ⟨h.differentiableAt,fun i => ?_⟩
    rw [sphericalStress_divergence t d y hy.1 hy.2]
    rw [show fderiv ℝ (fun y => p (sphereRadiusSq y)) y = _ from h.fderiv]
    simp [radiusBasis,Pi.smul_apply,smul_eq_mul]
    ring

end
end Ericksen.Local
