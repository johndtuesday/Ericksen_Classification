import Ericksen.MovingCircleTest
import Ericksen.FarCircleGeometry

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- At a fixed simple positive spectrum with isolated brackets, the circle test
has a single threshold for all sufficiently large physical dilations. The
source and target screws keep their angular parts while their pitches vary. -/
theorem far_circle_threshold (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (ss : c.source.spin≠0) (H : ℝ) :
    ∃ L : ℝ,0<L ∧ ∀ (r : ℝ) (pr : 0<r),L≤r → ∀ (f : BasedFrame d),(farCircle c r pr).Realized f → ∀ θ : ℝ,
      L≤‖brackets f.state‖ →
      let F:=circleReciprocal f (scaledScrew c.source r) (scaledScrew c.target r) (r⁻¹ • c.axisPoint) c.radius θ
      H<F 0 ∧ 0<(F 0)⁻¹ ∧ 1≤‖brackets f.state‖*(F 0)⁻¹^2 ∧
        (deriv F 0=0 → 0<deriv (deriv F) 0) := by
  classical
  let Good (r : ℝ) (f : BasedFrame d) (θ : ℝ):=
    let F:=circleReciprocal f (scaledScrew c.source r) (scaledScrew c.target r) (r⁻¹ • c.axisPoint) c.radius θ
    H<F 0 ∧ 0<(F 0)⁻¹ ∧ 1≤‖brackets f.state‖*(F 0)⁻¹^2 ∧
      (deriv F 0=0 → 0<deriv (deriv F) 0)
  by_contra fail
  have bad (n : ℕ) : ∃ (r : ℝ) (pr : 0<r), (n:ℝ)+1≤r ∧ ∃ f : BasedFrame d,(farCircle c r pr).Realized f ∧ ∃ θ : ℝ,
      (n:ℝ)+1≤‖brackets f.state‖ ∧ ¬Good r f θ:=by
    by_contra! all
    apply fail
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    intro r pr hr f ok θ hi
    exact all r pr hr f ok θ hi
  choose r pr farR g ok θ big wrong using bad
  have nz n : brackets (g n).state≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(n:ℝ)+1) (big n))
  have high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop:=by
    apply tendsto_atTop_mono big
    exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have far : Tendsto r atTop atTop:=tendsto_atTop_mono farR
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let s:=farMotion c.source r far
  let t:=farMotion c.target r far
  obtain ⟨ψ,u,v,mono,nu,nv,acc,uc,vc⟩:=far_circle_velocity_limits pos c ss pr far g ok
  let S:=s.subsequence ψ mono
  let T:=t.subsequence ψ mono
  let band:=(far_circle_band c pr far g ok).subsequence ψ mono
  have sm n : S.motion n=scaledScrew c.source (r (ψ n)):=farMotion_at c.source far (ψ n)
  have tm n : T.motion n=scaledScrew c.target (r (ψ n)):=farMotion_at c.target far (ψ n)
  obtain ⟨ι,_,raw,amp,sign⟩:=moving_circle_test d iso pos inj (g ∘ ψ) (fun n=>nz _)
    (high.comp mono.tendsto_atTop) S T u v nu nv acc uc vc
    (fun n=>by rw [sm,tm]; exact (ok _).push) band c.forwardSlope c.inverseSlope
    (fun n=>by rw [sm]; exact (ok _).forward) (fun n=>by rw [tm]; exact (ok _).inverse)
    c.radius c.radius_pos (θ ∘ ψ)
  let F n:=circleReciprocal (g (ψ (ι n))) (S.motion (ι n)) (T.motion (ι n))
    (band.center (ι n)) c.radius (θ (ψ (ι n)))
  have goodAmplitude : ∀ᶠ n in atTop,H<F n 0 ∧ 0<(F n 0)⁻¹ ∧
      1≤‖brackets (g (ψ (ι n))).state‖*(F n 0)⁻¹^2:=by
    filter_upwards [raw.eventually_gt_atTop H,raw.eventually_gt_atTop 0,amp.eventually_ge_atTop 1] with n h p a
    exact ⟨h,inv_pos.mpr p,a⟩
  have violates : ∀ᶠ n in atTop,¬(deriv (F n) 0=0 → 0<deriv (deriv (F n)) 0):=
    goodAmplitude.mono fun n hn law => wrong (ψ (ι n)) (by
      unfold Good
      have all:=And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2 law))
      simpa only [F,sm,tm] using all)
  have crit:=violates.mono (fun n h => Classical.byContradiction (fun ne => h (fun eq => (ne eq).elim)))
  exact ((sign crit).and violates).exists.elim (fun _ h => h.2 (fun _ => h.1))

end
end Ericksen.Plane.ScrewExterior
