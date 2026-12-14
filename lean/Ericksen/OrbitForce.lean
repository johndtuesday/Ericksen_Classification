import Ericksen.OrbitPushforward
import Ericksen.CylinderOrbitRows

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Compatibility Cartesian Phase Frame Tilt
open scoped ContDiff

/-- The marked radial line uses fixed Cartesian directions, including height. -/
def ray (z r : ℝ) : V := ![r,0,z]

theorem ray_derivative (z r : ℝ) : HasDerivAt (ray z) (basisVector 0) r := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i
  · simpa [ray,basisVector] using hasDerivAt_id' r
  · simpa [ray,basisVector] using hasDerivAt_const r (0:ℝ)
  · simpa [ray,basisVector] using hasDerivAt_const r z

/-- The Cartesian Gram entries are precisely the readings of the two images
of Cartesian unit vectors. -/
theorem entry_reading (f : V → V) {x : V} (df : DifferentiableAt ℝ f x) (i j : Fin 3) :
    pullMetric f x i j=derivativeMetric f x (basisVector i) (basisVector j) := by
  unfold pullMetric; rw [chartJac_eq df]; rfl

private theorem generator_deriv (g : Generator 0) (x : V) : HasFDerivAt g.field g.rotation x := by
  simpa [Generator.field] using g.rotation.hasFDerivAt.add_const g.translation

/-- Lie invariance of the physical Gram entries from the matched generator
equation in the two Cartesian bodies. -/
theorem matched_reading (f : V → V) (g h : Generator 0) {x : V} (sf : ContDiffAt ℝ 2 f x)
    (pair : ∀ᶠ z in 𝓝 x,fderiv ℝ f z (g.field z)=h.field (f z)) (i j : Fin 3) :
    along g.field (fun z => pullMetric f z i j) x =
      -(derivativeMetric f x (g.rotation (basisVector i)) (basisVector j)
      +derivativeMetric f x (basisVector i) (g.rotation (basisVector j))) := by
  have eq := development_lie_reading f g.field h.field sf (generator_deriv g x).differentiableAt
    (generator_deriv h _).differentiableAt (pair.mono fun _ e => e.symm) (basisVector i) (basisVector j)
  rw [(generator_deriv h _).fderiv,(generator_deriv g _).fderiv,h.skew] at eq
  have read : (fun z => pullMetric f z i j) =ᶠ[𝓝 x] fun z => derivativeMetric f z (basisVector i) (basisVector j) :=
    (sf.eventually (by norm_num)).mono fun z hz => entry_reading f (hz.differentiableAt (by norm_num)) i j
  rw [along_eq read]; linarith

/-- Actual universal equilibrium gives one constant longitudinal force for
each matched Euclidean Killing generator in the source. -/
theorem matched_force (c : Chart) (inc : incompressible c) (g h : Generator 0)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    ∃ P : ℝ,∀ᶠ x in 𝓝 c.base.coords,dot (divergence (pullMetric (placed c)) x) (g.field x)=P := by
  obtain ⟨p,_,bal,_⟩ := metric_pressures_of_incompressible c inc
  have reg (x) (hx : x∈c.source) : ContDiffAt ℝ 2 (placed c) x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  apply Exists.intro (forceSlope (placed c) g c.base.coords)
  apply forceSlope_germ g h _ (reg _ c.hasBase) _ bal
  filter_upwards [pair,c.openSource.mem_nhds c.hasBase] with x e hx
  exact ⟨(reg x hx).differentiableAt (by norm_num),e⟩

/-- The two canonical orbit fields here are an axial translation and a
translation or rotation with angular speed b. L is the second field's
tangential speed on the chosen Cartesian ray. -/
theorem ray_force_equations (c : Chart) (inc : incompressible c) (g h k : Generator 0)
    (z o b : ℝ) (L : ℝ → ℝ) (mark : c.base.coords=ray z o)
    (vel : ∀ r,g.field (ray z r)=L r • basisVector 1)
    (spin₁ : g.rotation (basisVector 1)=(-b) • basisVector 0)
    (spin₂ : g.rotation (basisVector 2)=0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x))
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    let C := pullMetric (placed c); let U := fun r => C (ray z r) 1 0; let V₀ := fun r => C (ray z r) 2 0
    ∃ P Q : ℝ,∀ᶠ r in 𝓝 o,DifferentiableAt ℝ U r ∧ DifferentiableAt ℝ V₀ r ∧
      L r*deriv U r+2*b*U r=P ∧ L r*deriv V₀ r+b*V₀ r=L r*Q := by
  let f := placed c; let C := pullMetric f; let Z := constantTranslation (basisVector 2)
  have za : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ f x (Z.field x)=k.field (f x) := by
    simpa only [Z,constantTranslation_field] using ax
  obtain ⟨P,p⟩ := matched_force c inc g h pair
  obtain ⟨Q,q⟩ := matched_force c inc Z k za
  have path : Tendsto (ray z) (𝓝 o) (𝓝 c.base.coords) := mark ▸ (ray_derivative z o).continuousAt.tendsto
  refine ⟨P,Q,?_⟩
  filter_upwards [path.eventually p,path.eventually q,path.eventually (eventually_eventually_nhds.mpr pair),
    path.eventually (eventually_eventually_nhds.mpr za),path.eventually (c.openSource.mem_nhds c.hasBase)] with r pr qr gp zp src
  let x := ray z r
  have sf : ContDiffAt ℝ 2 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).of_le (by decide)
  have sm (i j : Fin 3) := pullMetric_diff f sf i j
  have der (i j : Fin 3) : HasDerivAt (fun t => C (ray z t) i j) (partialD 0 (fun y => C y i j) x) r :=
    (show HasFDerivAt (fun y => C y i j) (fderiv ℝ (fun y => C y i j) x) (ray z r) from (sm i j).hasFDerivAt).comp_hasDerivAt r (ray_derivative z r)
  have zero (i j : Fin 3) : partialD 2 (fun y => C y i j) x=0 := by
    have m := matched_reading f Z k sf zp i j
    change fderiv ℝ (fun z => C z i j) x ((constantTranslation (basisVector 2)).field x) = _ at m
    rw [constantTranslation_field] at m
    simpa [Z,partialD,constantTranslation,derivativeMetric,dot] using m
  have weight (i j : Fin 3) := matched_reading f g h sf gp i j
  have value (i j : Fin 3) : along g.field (fun y => C y i j) x=L r*partialD 1 (fun y => C y i j) x := by
    change fderiv ℝ _ x (g.field (ray z r))=_
    rw [vel,map_smul]; rfl
  have sc₁ (t : ℝ) (i j : Fin 3) : derivativeMetric f x (t • basisVector i) (basisVector j)=t*C x i j := by
    change _=t*pullMetric f x i j
    rw [entry_reading f (sf.differentiableAt (by norm_num))]; simp [derivativeMetric,map_smul,dot,Finset.mul_sum,mul_assoc]
  have sc₂ (t : ℝ) (i j : Fin 3) : derivativeMetric f x (basisVector i) (t • basisVector j)=t*C x i j := by
    change _=t*pullMetric f x i j
    rw [entry_reading f (sf.differentiableAt (by norm_num))]; simp [derivativeMetric,map_smul,dot,Finset.mul_sum,mul_left_comm]
  have t := weight 1 1; have s := weight 2 1
  rw [show along g.field (fun y => pullMetric f y 1 1) x=_ from value 1 1,spin₁,sc₁,sc₂] at t
  rw [show along g.field (fun y => pullMetric f y 2 1) x=_ from value 2 1,spin₂,spin₁,sc₂] at s
  have sym : C x 0 1=C x 1 0 := pullMetric_symmetric f x 0 1
  have d0 : derivativeMetric f x 0 (basisVector 1)=0 := by simp [derivativeMetric,dot]
  rw [d0,zero_add] at s
  have div (i : Fin 3) : divergence C x i=partialD 0 (fun y => C y i 0) x +partialD 1 (fun y => C y i 1) x := by
    change (∑ j : Fin 3,partialD j (fun y => C y i j) x)=_
    rw [Fin.sum_univ_three,zero,add_zero]
  change dot (divergence C x) (g.field (ray z r))=P at pr
  change dot (divergence C x) (Z.field x)=Q at qr
  rw [vel] at pr
  have lp : L r*divergence C x 1=P := by simpa [dot,basisVector,mul_comm] using pr
  have lq : divergence C x 2=Q := by simpa [Z,constantTranslation_field,dot,basisVector] using qr
  rw [div] at lp lq
  refine ⟨(der 1 0).differentiableAt,(der 2 0).differentiableAt,?_,?_⟩
  · rw [(der 1 0).deriv]; rw [sym] at t; linear_combination lp - t
  · rw [(der 2 0).deriv]; linear_combination L r*lq - s

end
end Ericksen.OrbitPair
