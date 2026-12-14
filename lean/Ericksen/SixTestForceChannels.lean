import Ericksen.PhysicalSpectralChannels

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The three nonlinear force channels before equation (9.2), as actual
Cartesian spatial fields. -/
def nonlinearForceChannels (c:Chart) (x:V) : Fin 3→V :=
  let B:=spatialB c x
  let s:=invariantGradient (fun y=>tracePair (spatialB c y) 0) x
  let t:=invariantGradient (fun y=>tracePair (spatialB c y) 1) x
  ![B.mulVec s,B.mulVec t-B.adjugate.mulVec s,B.adjugate.mulVec t]

/-- From the six original pressure germs on a regular ball, each of the
three nonlinear channels is one smooth function of the chosen invariant
times its actual Cartesian gradient. Both choices of regular invariant
and all spectral multiplicities are included. -/
theorem six_test_force_channels {c:Chart} {o:V} {r:ℝ} (ball:regularSixTestBall c o r) :
    let I:=fun (i:Fin 2) y=>tracePair (spatialB c y) i
    ∃ j:Fin 2,∀ z∈Metric.ball o r,invariantGradient (I j) z≠0 ∧
      ∃ K:Fin 3→ℝ→ℝ,(∀ l,ContDiffAt ℝ ∞ (K l) (I j z)) ∧
        ∀ᶠ y in 𝓝 z,∀ l,nonlinearForceChannels c y l=K l (I j y) • invariantGradient (I j) y := by
  intro I
  obtain ⟨j,all⟩:=six_test_principal_profile ball
  refine ⟨j,?_⟩;intro z hz
  obtain ⟨nz,D,H,sd,sh,law⟩:=all z hz
  let u:=I j
  have su:ContDiffAt ℝ ∞ u z:=(contDiffAt_pi.mp (tracePair_smooth c z (ball.2.1 hz))) j
  have dp:0<D (u z):=physical_principal_value_positive (ball.2.1 hz) nz (law.self_of_nhds j).2
  have grad (i:Fin 2):∀ᶠ y in 𝓝 z,invariantGradient (I i) y=deriv (H i) (u y) • invariantGradient u y:=
    gradient_of_profile_germ su (sh i) (law.mono fun y h=>(h i).1)
  let K:Fin 3→ℝ→ℝ:=![fun t=>D t*deriv (H 0) t,fun t=>D t*deriv (H 1) t-(D t)⁻¹*deriv (H 0) t,fun t=>(D t)⁻¹*deriv (H 1) t]
  have der (i:Fin 2):ContDiffAt ℝ ∞ (deriv (H i)) (u z):=((sh i).fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  have inv:ContDiffAt ℝ ∞ (fun t=>(D t)⁻¹) (u z):=sd.inv dp.ne'
  refine ⟨nz,K,fun l=>?_,?_⟩
  · fin_cases l
    · exact sd.mul (der 0)
    · exact (sd.mul (der 1)).sub (inv.mul (der 0))
    · exact inv.mul (der 1)
  filter_upwards [Metric.isOpen_ball.mem_nhds hz,law,grad 0,grad 1,su.continuousAt.tendsto.eventually (sd.continuousAt.eventually_ne dp.ne')] with y hy eq g0 g1 d0
  have rc (i:Fin 2): (spatialB c y).adjugate.mulVec (invariantGradient (I i) y)=(D (u y))⁻¹ • invariantGradient (I i) y:=
    reciprocal_principal_reading d0 (ball.2.2.1 y hy) (eq i).2
  intro l
  fin_cases l
  · change (spatialB c y).mulVec (invariantGradient (I 0) y)=_
    rw [(eq 0).2,g0,smul_smul];rfl
  · change (spatialB c y).mulVec (invariantGradient (I 1) y)-(spatialB c y).adjugate.mulVec (invariantGradient (I 0) y)=_
    rw [(eq 1).2,rc 0,g1,g0,smul_smul,smul_smul,←sub_smul];rfl
  · change (spatialB c y).adjugate.mulVec (invariantGradient (I 1) y)=_
    rw [rc 1,g1,smul_smul];rfl
end
end Ericksen.Variable
