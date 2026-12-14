import Ericksen.PhysicalPolarPrism

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- The pressure and actual projector readings of a developed family satisfy all
regularity, slicing and equilibrium hypotheses of the signed pressure test prism.
The same global pressure works for all scales, angle intervals and axial slabs. -/
theorem developed_pressure_prisms {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (o : V) :
    ∃ P : V→ℝ,P o=0 ∧
      (∀ x,HasFDerivAt P ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp
        (fderiv ℝ tubeLogPosition x)) x) ∧
      ∀ (l h a T b k : ℝ),0<b → k*k=1 → ∃ p : PolarPressurePrism l h a T b,
        p.pressure=P ∘ polarPrismLabel b k ∧ p.angular=(fun y=>polarPrismRows g i b k y 1) ∧
        p.radial=(fun y=>polarPrismRows g i b k y 0) ∧ p.axial=(fun y=>polarPrismRows g i b k y 2) := by
  obtain ⟨P,zero,dP⟩:=developed_polar_pressure g i o
  refine ⟨P,zero,dP,?_⟩
  intro l h a T b k pb pk
  let B:=Icc a (a+T) ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc l h)
  let R:=fun (j : Fin 3) (y : ℝ×(ℝ×ℝ))=>polarPrismRows g i b k y j
  let vr : ℝ×(ℝ×ℝ):=(0,1,0)
  let vz : ℝ×(ℝ×ℝ):=(0,0,1)
  let D:=fun j (v : ℝ×(ℝ×ℝ)) y=>fderiv ℝ (R j) y v
  have pos {y : ℝ×(ℝ×ℝ)} (hy : y∈B) : 0<b*y.2.1:=mul_pos pb (lt_of_lt_of_le zero_lt_one hy.2.1.1)
  have reg (j : Fin 3) {y} (hy : y∈B) : ContDiffAt ℝ ∞ (R j) y:=polar_prism_rows_smooth g i j b k y (pos hy)
  have cont (j) : ContinuousOn (R j) B:=fun _ hy=>(reg j hy).continuousAt.continuousWithinAt
  have contD (j v) : ContinuousOn (D j v) B:=fun y hy=>(((reg j hy).fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=v))).continuousAt.continuousWithinAt
  have dr (t r z : ℝ) (mem : (t,r,z)∈B) : HasDerivAt (fun s=>R 0 (t,s,z)) (D 0 vr (t,r,z)) r:=by
    have path : HasDerivAt (fun s : ℝ=>(t,s,z)) vr r:=(hasDerivAt_const r t).prodMk ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))
    exact ((reg 0 mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r path
  have dz (t r z : ℝ) (mem : (t,r,z)∈B) : HasDerivAt (fun s=>R 2 (t,r,s)) (D 2 vz (t,r,z)) z:=by
    have path : HasDerivAt (fun s : ℝ=>(t,r,s)) vz z:=(hasDerivAt_const z t).prodMk ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))
    exact ((reg 2 mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z path
  refine ⟨⟨P ∘ polarPrismLabel b k,R 1,R 0,R 2,D 0 vr,D 2 vz,cont 1,cont 0,cont 2,contD 0 vr,contD 2 vz,
    fun t ht r hr z hz=>dr t r z ⟨ht,hr,hz⟩,fun t ht r hr z hz=>dz t r z ⟨ht,hr,hz⟩,?_⟩,rfl,rfl,rfl,rfl⟩
  intro t ht u hu
  have mem : (t,u.1,u.2)∈B:=⟨ht,hu⟩
  have law:=physical_prism_angular_rate g i P b k t u.1 u.2 pk (pos mem) (dP _)
  exact law.congr_deriv (by rw [(dr t u.1 u.2 mem).deriv,(dz t u.1 u.2 mem).deriv])

/-- The signed weak identity on every finite angular prism now uses the same
actual projector pressure at both endpoints and the family's measured stresses. -/
theorem developed_pressure_weak_identity {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (o : V) :
    ∃ P : V→ℝ,P o=0 ∧ ∀ (l h a T b k : ℝ),l≤h → 0<T → 0<b → k*k=1 → ∀ w : PolarTubeTest l h,
    let R:=polarPrismRows g i b k
    polarBoxIntegral l h (fun x=>polarTestWeights w x 0*(P (polarPrismLabel b k (a+T,x))-P (polarPrismLabel b k (a,x))))=
      polarBoxIntegral l h (fun x=>polarTestWeights w x 0*(R (a+T,x) 1-R (a,x) 1))+
        ∫ t in a..a+T,polarBoxIntegral l h (fun x=>polarTestWeights w x 1*R (t,x) 0-b*polarTestWeights w x 2*R (t,x) 2) := by
  obtain ⟨P,zero,_,pr⟩:=developed_pressure_prisms g i o
  refine ⟨P,zero,?_⟩
  intro l h a T b k ord time pb pk w
  obtain ⟨p,hp,hj,hr,hz⟩:=pr l h a T b k pb pk
  simpa only [hp,hj,hr,hz,Function.comp_apply] using polar_pressure_weak_identity ord time w p

end
end Ericksen.Plane.Dilation
