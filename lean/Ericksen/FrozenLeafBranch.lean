import Ericksen.FixedLeafCoordinateLine
import Ericksen.MeasuredSeparatedRulers
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- On a branch where the first length is horizontally constant,
restrict the two measured equations to one coordinate line. The other
length is positive. Both ODEs have the same constants on its interval. -/
theorem frozen_leaf_branch_impossible {a b : V → ℝ} {z : V} (i j : Fin 3)
    {d₁ d₂ d₃ f g : ℝ} (p₁ : 0<d₁) (p₂ : 0<d₂) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (nf : f≠0)
    (sa : ContDiffAt ℝ 2 a z) (sb : ContDiffAt ℝ 2 b z)
    (ax : pd i a =ᶠ[𝓝 z] fun _=>0) (ay : pd j a =ᶠ[𝓝 z] fun _=>0)
    (rows : ∀ᶠ y in 𝓝 z,separatedRulerRows d₁ d₂ d₃ (Real.exp (a y)) (Real.exp (b y)) f g
      (pd j a y) (pd i b y) (pd j (pd j a) y) (pd i (pd i b) y)) : False := by
  let ray:=fixedLeafLine z i
  let B:=fun t=>Real.exp (b (ray t))
  let A:=Real.exp (a z)
  let c:=(d₁-d₂)*d₁/(4*d₂*(d₃-d₁))
  have cn : c≠0:=div_ne_zero (mul_ne_zero (sub_ne_zero.mpr d12) p₁.ne') (mul_ne_zero (by positivity) (sub_ne_zero.mpr d31))
  obtain ⟨pt,dr,_⟩:=fixed_leaf_line_calculus z i
  have lim : Tendsto ray (𝓝 0) (𝓝 z):=by simpa only [pt] using (dr 0).continuousAt.tendsto
  have fixed:=fixed_leaf_line_constant i ((sa.eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by decide)) ax
  have reduce := (rows.and (eventually_eventually_nhds.mpr ay)).mono fun y ⟨r,zero⟩=>by
    have sz : pd j a y=0:=zero.self_of_nhds
    have szz : pd j (pd j a) y=0:=by simpa [pd] using pd_congr zero j
    rw [sz,szz] at r
    exact frozen_horizontal_rows p₁.ne' p₂.ne' d31 (Real.exp_ne_zero _) (Real.exp_ne_zero _) r
  obtain ⟨db,ddb,first,second⟩:=fixed_leaf_length_jet i sb
  apply frozen_leaf_ode_incompatible (B:=B) (x:=0) (c:=c) (α:=f^2/A^2) (β:=d₂/d₁*A^2*g^2)
    (Real.exp_pos _) cn (div_pos (sq_pos_of_ne_zero nf) (sq_pos_of_ne_zero (Real.exp_ne_zero _))) (by dsimp [A];positivity) db ddb
  · filter_upwards [lim.eventually reduce,fixed,first] with t r ha rate
    have val : a (ray t)=a z:=ha
    have e:=r.1;rw [val] at e
    exact (congrArg (·^2) rate).trans e
  · have e:=reduce.self_of_nhds.2
    exact second.trans (by simpa only [B,ray,pt,A,c] using e)

/-- A neighborhood carrying the separated rows, two nonzero weights,
and the zero product of the remaining length derivatives is impossible.
The proof reselects a local branch wherever a factor is nonzero. -/
theorem separated_zero_product_impossible {a b : V → ℝ} {z : V} {d₁ d₂ d₃ f g : ℝ}
    (p₁ : 0<d₁) (p₂ : 0<d₂) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂) (nf : f≠0) (ng : g≠0)
    (sa : ContDiffAt ℝ 2 a z) (sb : ContDiffAt ℝ 2 b z)
    (sep : ∀ᶠ y in 𝓝 z,pd 1 a y=0 ∧ pd 2 b y=0 ∧ pd 2 a y*pd 1 b y=0)
    (rows : ∀ᶠ y in 𝓝 z,separatedRulerRows d₁ d₂ d₃ (Real.exp (a y)) (Real.exp (b y)) f g
      (pd 2 a y) (pd 1 b y) (pd 2 (pd 2 a) y) (pd 1 (pd 1 b) y)) : False := by
  have ay : pd 2 a =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [eventually_eventually_nhds.mpr sep,eventually_eventually_nhds.mpr rows,
      sa.eventually (by norm_num),sb.eventually (by norm_num)] with y ind m u v
    by_contra nz
    have da : ContinuousAt (pd 2 a) y:=((u.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have bx : pd 1 b =ᶠ[𝓝 y] fun _=>0 := (ind.and (da.eventually_ne nz)).mono fun _ h=>(mul_eq_zero.mp h.1.2.2).resolve_left h.2
    exact frozen_leaf_branch_impossible 2 1 p₂ p₁ d12.symm d32 ng v u (ind.mono fun _ h=>h.2.1) bx (m.mono fun _ h=>exchange_separated_rows h)
  exact frozen_leaf_branch_impossible 1 2 p₁ p₂ d12 d31 nf sa sb (sep.mono fun _ h=>h.1) ay rows
end
end Ericksen.OneTwist
