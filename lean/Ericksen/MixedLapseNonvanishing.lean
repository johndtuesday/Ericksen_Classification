import Ericksen.FrozenLeafBranch
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- On an actual paired development with two active twists at the mark,
the mixed lapse Hessian cannot vanish on a neighborhood. Only positivity
and pairwise distinction of the ruler weights are needed. -/
theorem mixed_lapse_cannot_vanish {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0) :
    ¬∀ᶠ y in 𝓝 F.base.coords,pairLapseHessian u v 1 1 y 0 1=0 := by
  intro mixed
  let z:=F.base.coords
  let a:=fun y=> -u y-v y
  let f:=fun y=>Real.exp (a y)^4*pd 2 P y
  let g:=fun y=>Real.exp (v y)^4*pd 1 Q y
  have nf : f z≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) p
  have ng : g z≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) q
  have sep:=mixed_zero_separates_lengths base p₁ p₂ p₃ d12 law p q mixed
  have fg:=mixed_zero_freezes_shears base p₁ p₂ p₃ d12 law p q mixed
  obtain ⟨su,sv,_,_,_,_,_⟩:=law.self_of_nhds
  apply separated_zero_product_impossible p₁ p₂ d12 d31 d32 nf ng ((su.neg.sub sv).of_le (by decide)) (sv.of_le (by decide)) sep
  filter_upwards [law,eventually_eventually_nhds.mpr sep,fg,developed_pair_gauss_codazzi base p₁ p₂ p₃ d12 law,
    shared_pair_curvature base p₁ p₂ p₃ law] with y h s frozen gauss curv
  obtain ⟨us,vs,ps,qs,_,_,_⟩:=h
  have normal:=measured_pair_normal_logs (us.of_le (by decide)) (vs.of_le (by decide)) (ps.of_le (by decide))
    (qs.of_le (by decide)) p₁.ne' p₂.ne' curv
  have rows:=measured_separated_rulers (us.of_le (by decide)) (vs.of_le (by decide)) p₁.ne' p₂.ne'
    (s.mono fun _ e=>e.1) (s.mono fun _ e=>e.2.1) gauss normal
  change separatedRulerRows _ _ _ _ _ (f y) (g y) _ _ _ _ at rows
  rwa [show f y=f z from frozen.1,show g y=g z from frozen.2] at rows

/-- The mixed-Hessian exclusion at any shared source mark, using the
same placements. The two charts need only contain that mark. -/
theorem mixed_lapse_at_source {F J : Chart} {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (hf : z∈F.source) (hj : z∈J.source) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 z,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P z≠0) (q : pd 1 Q z≠0) : ¬∀ᶠ y in 𝓝 z,pairLapseHessian u v 1 1 y 0 1=0 :=
  mixed_lapse_cannot_vanish (F:={F with base:=⟨z⟩,hasBase:=hf}) (J:={J with base:=⟨z⟩,hasBase:=hj})
    rfl p₁ p₂ p₃ d12 d31 d32 law p q
end
end Ericksen.OneTwist
