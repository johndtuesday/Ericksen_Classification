import Ericksen.PolarSlabDivergence
import Mathlib.Analysis.ODE.PicardLindelof
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The whole director dyad in neighboring based charts agrees with the
dyad of the single chart based at the chosen lift. -/
theorem pole_developed_dyad_germ {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (x : V) :
    ∀ᶠ y in 𝓝 x,let D:=fun z => poleDirector (g.frame z) j (tubeLogPosition y)
      vecMulVec (D y) (D y)=vecMulVec (D x) (D x) := by
  have fixed := pole_director_germ pos inj (g.frame x)
  rw [g.mark] at fixed
  filter_upwards [g.coherent x,tube_log_position_smooth.continuous.continuousAt.tendsto.eventually fixed] with y same fg
  have moving := (pole_director_germ pos inj (g.frame y)).self_of_nhds.2 j
  rw [g.mark] at moving
  exact moving.symm.trans (((material_projector_force_germ d j same).1.self_of_nhds).trans (fg.2 j))

/-- Division by the signed radial reading depends only on the dyad.
The identity includes the totalized value at a zero denominator. -/
theorem pole_normalization_of_dyad (R : V) {a b : V} (eq : vecMulVec a a=vecMulVec b b) :
    (dot R a)⁻¹ • a=(dot R b)⁻¹ • b := by
  have column (k) : dot R a*a k=dot R b*b k := by
    simp only [dot,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h : a i*a k=b i*b k:=congrArg (fun M : Mat => M i k) eq
    linear_combination R i*h
  have sq : dot R a*dot R a=dot R b*dot R b := by
    conv_lhs => rhs; unfold dot
    conv_rhs => rhs; unfold dot
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination R i*column i
  rcases mul_self_eq_mul_self_iff.mp sq with h|h
  · by_cases z : dot R b=0
    · simp [h,z]
    ext k
    have same:=column k
    rw [h] at same
    simp [h,mul_left_cancel₀ z same]
  · by_cases z : dot R b=0
    · simp [h,z]
    ext k
    have same:=column k
    rw [h,neg_mul] at same
    have neg : a k= -b k:=mul_left_cancel₀ z (by linarith only [same] : dot R b*a k=dot R b*(-b k))
    simp [h,neg]

/-- Logarithmic lift associated to physical radius, unwrapped azimuth, and height. -/
def poleRadiusLabel (x : V) : V := ![Real.log (x 0),x 1,x 2]

/-- The actual unit director in the chart marked at these cylindrical coordinates. -/
def poleRadiusDirector {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3) (x : V) : V :=
  let y:=poleRadiusLabel x
  poleDirector (g.frame y) j (tubeLogPosition y)

/-- Cartesian principal velocity normalized to have radial component one. -/
def poleRadialTangent (θ : ℝ) (D : V) : V := (dot (tubeRadialUnit θ) D)⁻¹ • D

/-- Actual principal-line ODE in physical radius, lifted azimuth, and height. -/
def poleRadiusVelocity {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3) (x : V) : V :=
  let v:=poleRadialTangent (x 1) (poleRadiusDirector g j x)
  ![1,dot (tubeAngularUnit (x 1)) v/(x 0),v 2]

/-- At every positive radius with nonzero radial component, the unwrapped
principal-line ODE is locally C¹, even for independently signed charts. -/
theorem pole_radius_velocity_regular {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (x : V) (px : 0<x 0)
    (rad : dot (tubeRadialUnit (x 1)) (poleRadiusDirector g j x)≠0) :
    ContDiffAt ℝ 1 (poleRadiusVelocity g j) x := by
  let y:=poleRadiusLabel x
  let A (z : V):=poleDirector (g.frame y) j (tubeLogPosition (poleRadiusLabel z))
  have ev (k : Fin 3) : ContDiffAt ℝ 1 (fun z : V=>z k) x := (ContinuousLinearMap.proj k : V →L[ℝ] ℝ).contDiff.contDiffAt
  have lab : ContDiffAt ℝ 1 poleRadiusLabel x := by
    apply contDiffAt_pi.mpr;intro k;fin_cases k
    exacts [(ev 0).log px.ne',ev 1,ev 2]
  have ca : ContDiffAt ℝ 1 A x := by
    have h:=pole_director_two pos inj (g.frame y) j
    rw [g.mark] at h
    exact (h.of_le (by decide)).comp x ((tube_log_position_smooth.contDiffAt.of_le (by simp)).comp x lab)
  have co:=Real.contDiff_cos.contDiffAt.comp x (ev 1)
  have si:=Real.contDiff_sin.contDiffAt.comp x (ev 1)
  have row (k : Fin 3) : ContDiffAt ℝ 1 (fun z=> A z k) x := (contDiffAt_pi.mp ca) k
  have rr : ContDiffAt ℝ 1 (fun z=>dot (tubeRadialUnit (z 1)) (A z)) x := by
    simpa [dot,tubeRadialUnit,cyl,Fin.sum_univ_three] using (co.mul (row 0)).add (si.mul (row 1))
  have den:=rr.inv rad
  let v (z : V):=poleRadialTangent (z 1) (A z)
  have vreg : ContDiffAt ℝ 1 v x:=den.smul ca
  have vs (k : Fin 3):=contDiffAt_pi.mp vreg k
  let F (z : V) : V:=![1,dot (tubeAngularUnit (z 1)) (v z)/(z 0),v z 2]
  have Freg : ContDiffAt ℝ 1 F x := by
    apply contDiffAt_pi.mpr;intro k;fin_cases k
    · exact contDiffAt_const
    · apply ContDiffAt.div _ (ev 0) px.ne'
      simpa [dot,tubeAngularUnit,Fin.sum_univ_three] using (si.neg.mul (vs 0)).add (co.mul (vs 1))
    · exact vs 2
  apply Freg.congr_of_eventuallyEq
  filter_upwards [lab.continuousAt.tendsto.eventually (pole_developed_dyad_germ g pos inj j y)] with z h
  have eq:=pole_normalization_of_dyad (tubeRadialUnit (z 1)) h
  change (![1,_,_] : V)=![1,_,_]
  change poleRadialTangent (z 1) (poleRadiusDirector g j z)=v z at eq
  simp only [eq]

end
end Ericksen.Plane.Dilation
