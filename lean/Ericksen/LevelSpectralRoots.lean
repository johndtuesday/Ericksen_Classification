import Ericksen.RegularLevelFactorization
import Ericksen.TiltLevels
import Ericksen.CenteredEnergyNormal

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The characteristic determinant in three dimensions, expressed through
the two physical strain invariants and the determinant. -/
theorem strain_characteristic_readings (B:Mat) (a:ℝ) :
    (a • (1:Mat)-B).det=a^3-B.trace*a^2+B.adjugate.trace*a-B.det := by
  simp [det_fin_three,Matrix.trace,Fin.sum_univ_three,adjugate_fin_three,Matrix.one_apply]
  ring

/-- A continuous real eigenvalue with a fixed isochoric characteristic
cubic on a connected level is constant there, including across a meeting
of two roots. No choice of ordered roots is needed. -/
theorem constant_cubic_on_level {S:Set V} (conn:IsPreconnected S) {a:V→ℝ}
    (cont:ContinuousOn a S) {s t:ℝ}
    (root:∀ y∈S,(a y)^3-s*(a y)^2+t*(a y)-1=0) :
    ∀ x∈S,∀ y∈S,a x=a y := by
  let P:Polynomial ℝ:=Polynomial.X^3-Polynomial.C s*Polynomial.X^2+Polynomial.C t*Polynomial.X-1
  have nz:P≠0:=by intro h;have e:=congrArg (Polynomial.eval (0:ℝ)) h;norm_num [P] at e
  have finite:(a '' S).Finite:=(Polynomial.finite_setOf_isRoot nz).subset (by
    rintro _ ⟨x,h,rfl⟩;simp [Polynomial.IsRoot,P,root x h])
  have connected:=conn.image a cont
  have no {p q:ℝ} (hp:p∈a '' S) (hq:q∈a '' S) (lt:p<q) : False:=
    (Set.Icc_infinite lt) (finite.subset ((isPreconnected_iff_ordConnected.mp connected).out hp hq))
  intro x hx y hy;exact le_antisymm (le_of_not_gt (no (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)))
    (le_of_not_gt (no (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)))

/-- A smooth eigenvalue on a regular level patch is a smooth function of
one invariant. The inputs are smoothness, a regular scalar, and its two
one-variable characteristic coefficients. The third coefficient is unit
volume. No scalar eigenvalue profile is supplied. -/
theorem spectral_root_profile {u a:V→ℝ} {z:V} {s t:ℝ→ℝ}
    (su:ContDiffAt ℝ ∞ u z) (sa:ContDiffAt ℝ ∞ a z) (reg:invariantGradient u z≠0)
    (root:∀ᶠ y in 𝓝 z,(a y)^3-s (u y)*(a y)^2+t (u y)*(a y)-1=0) :
    ∃ A:ℝ→ℝ,ContDiffAt ℝ ∞ A (u z) ∧ ∀ᶠ y in 𝓝 z,a y=A (u y) := by
  have nz:fderiv ℝ u z≠0:=by intro e;apply reg;ext i;simp [invariantGradient,pd,e]
  have sa1:=sa.of_le (show (1:WithTop ℕ∞)≤∞ by decide)
  have near:=Filter.Eventually.and root (sa1.eventually (by decide))
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp near
  let U:=Metric.ball z r
  have levels (S:Set V) (cn:IsPreconnected S) (sub:S⊆U) (fixed:∀ x∈S,∀ y∈S,u x=u y) :
      ∀ x∈S,∀ y∈S,a x=a y:=by
    intro x hx
    apply constant_cubic_on_level cn (fun y hy=>(ball (sub hy)).2.continuousAt.continuousWithinAt) (s:=s (u x)) (t:=t (u x)) _ x hx
    intro y hy;rw [fixed x hx y hy];exact (ball (sub hy)).1
  obtain ⟨A,sA,agree⟩:=Ericksen.Tilt.regular_level_profile Metric.isOpen_ball (Metric.mem_ball_self pr) u a (su.of_le (by decide)) sa1 nz levels
  apply regular_scalar_factor su reg sa
  filter_upwards [eventually_eventually_nhds.mpr agree,((su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)),
    su.continuousAt.tendsto.eventually (sA.eventually (by decide))] with y eq du da
  intro v hv
  rw [(show a =ᶠ[𝓝 y] A ∘ u from eq).fderiv_eq,fderiv_comp _ (da.differentiableAt (by decide)) (du.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,hv,map_zero]
end
end Ericksen.Variable
