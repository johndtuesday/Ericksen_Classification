import Ericksen.SixPressureInvariantRank

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- On the actual regular six-test ball a single noncritical physical
invariant serves as coordinate. Both invariant readings and the common
normal eigenvalue are smooth functions of that coordinate on each germ.
The normal eigenvalue is measured by the Cartesian Rayleigh quotient. -/
theorem six_test_principal_profile {c:Chart} {o:V} {r:ℝ} (ball:regularSixTestBall c o r) :
    let I:=fun (i:Fin 2) y=>tracePair (spatialB c y) i
    ∃ j:Fin 2,∀ z∈Metric.ball o r,invariantGradient (I j) z≠0 ∧
      ∃ (D:ℝ→ℝ) (H:Fin 2→ℝ→ℝ),ContDiffAt ℝ ∞ D (I j z) ∧ (∀ i,ContDiffAt ℝ ∞ (H i) (I j z)) ∧
        ∀ᶠ y in 𝓝 z,∀ i:Fin 2,I i y=H i (I j y) ∧
          (spatialB c y).mulVec (invariantGradient (I i) y)=D (I j y) • invariantGradient (I i) y := by
  intro I
  obtain ⟨j,data⟩:=six_test_ball_invariant_profiles ball
  let u:=I j
  let G:=invariantGradient u
  let B:=spatialB c
  let a (x:V):=dot (G x) ((B x).mulVec (G x))/dot (G x) (G x)
  refine ⟨j,?_⟩;intro z hz
  have nz (x:V) (hx:x∈Metric.ball o r):dot (G x) (G x)≠0:=fun h=>(data x hx).1 (dotProduct_self_eq_zero.mp h)
  have sm (i:Fin 2):ContDiffAt ℝ ∞ (I i) z:=(contDiffAt_pi.mp (tracePair_smooth c z (ball.2.1 hz))) i
  have sg (i:Fin 3):ContDiffAt ℝ ∞ (fun x=>G x i) z:=pd_smooth (sm j) i
  have sb (i k:Fin 3):ContDiffAt ℝ ∞ (fun x=>B x i k) z:=(strain_entries_smooth c z (ball.2.1 hz) i k).1
  have sa:ContDiffAt ℝ ∞ a z:=
    (ContDiffAt.sum (s:=Finset.univ) fun i _=>(sg i).mul (ContDiffAt.sum (s:=Finset.univ) fun k _=>(sb i k).mul (sg k))).div (ContDiffAt.sum (s:=Finset.univ) fun i _=>(sg i).mul (sg i)) (nz z hz)
  have eig (x:V) (hx:x∈Metric.ball o r):∀ i,(B x).mulVec (invariantGradient (I i) x)=a x • invariantGradient (I i) x:=by
    obtain ⟨b,h⟩:=(data x hx).2.1
    have val:a x=b:=by
      dsimp only [a];rw [show (B x).mulVec (G x)=b • G x from h j]
      change dotProduct (G x) (b • G x)/dot (G x) (G x)=b
      rw [dotProduct_smul];exact mul_div_cancel_right₀ b (nz x hx)
    rw [val];exact h
  choose H smooth law using (data z hz).2.2
  have cubic:∀ᶠ x in 𝓝 z,(a x)^3-H 0 (u x)*(a x)^2+H 1 (u x)*a x-1=0:=by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz,law 0,law 1] with x hx s t
    have eq:=principal_reading_cubic (data x hx).1 (ball.2.2.1 x hx) (eig x hx j)
    change (a x)^3-I 0 x*(a x)^2+I 1 x*a x-1=0 at eq
    change I 0 x=H 0 (u x) at s
    change I 1 x=H 1 (u x) at t
    rwa [s,t] at eq
  obtain ⟨D,sd,de⟩:=spectral_root_profile (sm j) sa (data z hz).1 cubic
  refine ⟨(data z hz).1,D,H,sd,smooth,?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hz,Filter.eventually_all.mpr law,de] with x hx vals eq
  exact fun i=>⟨vals i,eq ▸ eig x hx i⟩
end
end Ericksen.Variable
