import Ericksen.SphericalSystemRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- System (B) on a physical angular frame at the given radius. Both
unknowns are actual derivatives of the angular gradient length. The signed
coefficient slopes used here require a nonzero mixed coefficient. -/
def regularFrameSystem (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (L K S U : ℝ) : Prop :=
  let G:=sphereGram T p r E
  let v:=angularCovector G 0
  let u:=G 0 0
  let M:=signedAngularShear G
  0<v → angularCovector G 1=0 → M≠0 →
    sphericalSystemB L K u (gradientSquare G) M (S-6*u) (U-6/u)
      (gradientSpeedRate (circleGram T p r E 0)) (gradientSpeedRate (circleGram T p r E 1))

/-- Equation (A), the transported inverse radial flux and the forward Poisson
equation imply (B) on the actual physical great circles. Fixed trace and
determinant data hold on a neighborhood so that the reconstruction can be
differentiated even when the parallel frame leaves gradient alignment. -/
theorem physical_adapted_system {F : V → V} (p q : V) (r : ℝ) (hr : 0<r) (E : Mat)
    (ort : E.transpose*E=1) (L K S U : ℝ) (reg : ContDiffAt ℝ 2 F (p+r • E 0))
    (law : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q)
    (met : ∀ᶠ z in 𝓝 (p+r • E 0),(chartJac F z).det=1 ∧ (pullMetric F z).trace=L ∧
      (pullMetric F z).adjugate.trace=K)
    (lap : sphereRadiusLaplacian F p q r E+6*radiusRatio F p q r E 0 0=S)
    (flux : inverseConeFlux (pullMetric F) p r E=U)
    (ext : angularExteriorIdentity (pullMetric F) p r E) :
    regularFrameSystem (pullMetric F) p r E L K S U := by
  let T:=pullMetric F
  let g:=circleGram T p r E
  let G:=sphereGram T p r E
  let v:=angularCovector G 0
  let u:=G 0 0
  let P:=S-6*u
  let M:=signedAngularShear G
  intro pos zero nm
  change 0<v at pos
  change angularCovector G 1=0 at zero
  change M≠0 at nm
  have base (j) : g j 0=G:=by simp [g,G,sphereGram,circleGram,circle_ruler_zero,coneCircle]
  have nu : u≠0:=(positive_spherical_gram p r E ort (reg.differentiableAt (by norm_num)) met.self_of_nhds.1).ne'
  have laws (j : Fin 2) : ∀ᶠ t in 𝓝 0,(g j t).transpose=g j t ∧ (g j t).det=1 ∧ (g j t).trace=L ∧ (g j t).adjugate.trace=K := by
    have tend:=(cone_circle_velocity p r E j.succ).continuousAt.tendsto
    rw [show coneCircle p r E j.succ 0=p+r • E 0 by simp [coneCircle]] at tend
    filter_upwards [tend.eventually met] with t h
    let B:=circleRuler E j t
    let z:=coneCircle p r E j.succ t
    have op:=circle_ruler_orthogonal E ort j t
    have pair:=orthogonal_gram_data (T:=T z) (by ext;exact pullMetric_symmetric ..) (by simp [T,pullMetric,det_mul,z,h.1]) op
    have ai:=BlockStress.adjugate_conj B (T z) op
    change (BlockStress.conjugate B (T z)).adjugate=_ at ai
    exact ⟨pair.1,pair.2,(OrbitPair.trace_orthogonal B _ op).trans h.2.1,
      (congrArg Matrix.trace ai).trans ((OrbitPair.trace_orthogonal B _ op).trans h.2.2)⟩
  have jet:=physical_radius_angular_jets p q r hr.ne' E reg law
  let bxy:=fun i j=>deriv (fun t=>angularCovector (g i t) j) 0
  let a:=bxy 0 0
  let b:=bxy 1 0
  have entry (j i k):=parallel_curve_differentiable T p r E j (pullMetric_diff F reg) i k
  have hv (i j) : HasDerivAt (fun t=>angularCovector (g i t) j) (bxy i j) 0 :=
    ((differentiableAt_const (2:ℝ)).mul (entry i j.succ 0)).hasDerivAt
  have diag : bxy 1 1=P-a := by
    have sum:=jet.2.2
    rw [Fin.sum_univ_two] at sum
    have val:=(radius_ratio_first_jet p q r hr.ne' E 0 (reg.differentiableAt (by norm_num)) (by simpa using law.self_of_nhds)).1
    change radiusRatio F p q r E 0 0=u at val
    change a+bxy 1 1=_ at sum
    dsimp only [P];rw [val] at lap;linarith
  have cross : bxy 0 1=b:=jet.2.1 0 1
  have ss : gradientSquare G=v^2:=by simp [gradientSquare,Fin.sum_univ_two,zero,v]
  have nzs : gradientSquare G≠0:=ss ▸ pow_ne_zero 2 pos.ne'
  have vx (i) : angularCovector (g i 0) 0=v:=by rw [base]
  have vy (i) : angularCovector (g i 0) 1=0:=by rw [base,zero]
  have rad (i) := gradient_speed_derivative (g i) pos (vx i) (vy i) (hv i 0) (hv i 1)
  let D:=transverseShape L K u (v^2)
  have vals:= (laws 0).self_of_nhds
  rw [base] at vals
  have row : G.adjugate 0 0=1/u+v^2*D/4 := by
    have h:=(regular_angular_readings G L K vals.1 vals.2.1 vals.2.2.1 vals.2.2.2 nu nzs).1
    simpa only [ss] using h
  have rates (i) := parallel_shape_variation (g i) L K v (angularCovector G i) (bxy i 0) (bxy i 1) pos.ne'
    (entry i) (laws i) (base i ▸ nu) (vx i) (vy i) (jet.1 i) (hv i 0) (hv i 1) (base i ▸ nm)
  have n:=rates 0
  have t:=rates 1
  dsimp only at n t
  rw [base,cross] at n
  rw [base,zero,diag] at t
  change sphericalSystemB L K u (gradientSquare G) M P (U-6/u) (gradientSpeedRate (g 0)) (gradientSpeedRate (g 1))
  rw [ss,(rad 0).2,(rad 1).2]
  apply system_rows_of_parallel_rates g L K u v M P U a b nu pos.ne' n t
  · change 6*G.adjugate 0 0+2*∑ i : Fin 2,deriv (fun t=>(g i t).adjugate 0 i.succ) 0=U at flux
    rw [Fin.sum_univ_two,row] at flux;exact flux
  · change deriv (fun t=>angularMetricWork (g 0 t) 1) 0-deriv (fun t=>angularMetricWork (g 1 t) 0) 0-
      (v*blockDivergence weightedShape T p r E 1-angularCovector G 1*blockDivergence weightedShape T p r E 0)-
      (v*deriv (fun t=>gradientSquare (g 1 t)) 0-angularCovector G 1*deriv (fun t=>gradientSquare (g 0 t)) 0)/(4*u)=0 at ext
    simpa only [zero,zero_mul,sub_zero,blockDivergence,Fin.sum_univ_two,(rad 1).1.deriv] using ext

end
end Ericksen.Plane.Dilation
