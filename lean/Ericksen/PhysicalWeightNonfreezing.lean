import Ericksen.FrozenWeightLine
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- If both logarithmic lengths are independent of the same horizontal
coordinate on a neighborhood, the mixed covariant lapse Hessian is zero
at the mark. This uses the volume relation log N = −log A−log B. -/
theorem one_axis_zero_hessian {u v : V → ℝ} {z : V} {i : Fin 3} (axis : i=1 ∨ i=2)
    (su : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ u y) (sv : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ v y)
    (zero : ∀ᶠ y in 𝓝 z,pd i (fun x=> -u x-v x) y=0 ∧ pd i v y=0) : pairLapseHessian u v 1 1 z 0 1=0 := by
  let a:=fun x=> -u x-v x
  have du : pd i u =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [su,sv,zero] with y us vs h
    have eq:=(first_leaf_log_partials (us.of_le (by decide)) (vs.of_le (by decide)) i).1
    rw [h.1,h.2] at eq; linarith
  have hess:= (horizontal_lapse_hessians (a:=a) (su.self_of_nhds.of_le (by decide))
    ((su.self_of_nhds.neg.sub sv.self_of_nhds).differentiableAt (by decide))
    (sv.self_of_nhds.differentiableAt (by decide)) (c:=1) (k:=1) one_ne_zero one_ne_zero).2.2
  change pairLapseHessian u v 1 1 z 0 1=_ at hess
  rw [hess]
  rcases axis with rfl|rfl
  · rw [(zero_partial_jet 2 su du).self_of_nhds,du.self_of_nhds,zero.self_of_nhds.2];ring
  · have eq:=pd_congr du 1
    simp only [pd,fderiv_const,ContinuousLinearMap.zero_apply] at eq
    rw [show pd 1 (pd 2 u) z=0 from eq,du.self_of_nhds,show pd 2 a z=0 from zero.self_of_nhds.1];ring

/-- On the region where the time derivative of a frozen shear is nonzero,
both lengths are constant along its axis to first order throughout a
neighborhood. This allows the mixed Hessian to be evaluated at the mark. -/
theorem active_frozen_axis {a b S T : V → ℝ} {i j : Fin 3} {z : V} {d₁ d₂ d₃ : ℝ}
    (d1 : d₁≠0) (d31 : d₃≠d₁)
    (data : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ b y ∧ ContDiffAt ℝ ∞ S y ∧
      ContDiffAt ℝ ∞ T y ∧ pd i S y=0 ∧ pd j T y=0 ∧ pd j S y≠0 ∧ pd i T y≠0 ∧
      directionalShearLaws i j a b S T d₁ d₂ d₃ y ∧ pd i (crossWeight a S j) y=0)
    (time : pd 0 (crossWeight a S j) z≠0) : ∀ᶠ y in 𝓝 z,pd i a y=0 ∧ pd i b y=0 := by
  have f:=cross_weight_smooth j data.self_of_nhds.1 data.self_of_nhds.2.2.1
  filter_upwards [eventually_eventually_nhds.mpr data,(pd_smooth f 0).continuousAt.eventually_ne time] with y d t
  apply frozen_weight_line d1 d31 (d.mono fun _ h=>h.1) (d.mono fun _ h=>h.2.1)
    (d.mono fun _ h=>h.2.2.1) (d.mono fun _ h=>h.2.2.2.1)
    (d.mono fun _ h=>h.2.2.2.2.1) (d.mono fun _ h=>h.2.2.2.2.2.1)
    d.self_of_nhds.2.2.2.2.2.2.1 d.self_of_nhds.2.2.2.2.2.2.2.1
    (d.mono fun _ h=>h.2.2.2.2.2.2.2.2.1) (d.mono fun _ h=>h.2.2.2.2.2.2.2.2.2) t

/-- Neither one of the two physical conserved shears can be spatially
frozen on a neighborhood of a two-active-shear mark. Each conclusion
holds separately; all coefficients and time derivatives come from the
actual common chart and its two Euclidean developments. -/
theorem physical_shear_nonfreezing {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0) :
    (¬∀ᶠ y in 𝓝 F.base.coords,pd 1 (crossWeight (fun x=> -u x-v x) P 2) y=0) ∧
    (¬∀ᶠ y in 𝓝 F.base.coords,pd 2 (crossWeight v Q 1) y=0) := by
  let z:=F.base.coords
  let a:=fun x=> -u x-v x
  let f:=crossWeight a P 2
  let g:=crossWeight v Q 1
  have active:=(pd_smooth law.self_of_nhds.2.2.1 2).continuousAt.eventually_ne p
  have active':=(pd_smooth law.self_of_nhds.2.2.2.1 1).continuousAt.eventually_ne q
  have ev:=developed_pair_evolution base p₁ p₂ p₃ law
  have ga:=developed_pair_gauss_codazzi base p₁ p₂ p₃ d12 law
  have dl:=((law.and ga).and ev).mono fun y h=>measured_directional_laws (h.1.1.1.of_le (by decide))
    (h.1.1.2.1.of_le (by decide)) d12 h.1.2 h.2
  have input:=(((law.and active).and active').and dl)
  have mh:=mixed_lapse_cannot_vanish base p₁ p₂ p₃ d12 d31 d32 law p q
  constructor <;> intro frozen <;> apply mh <;>
    filter_upwards [eventually_eventually_nhds.mpr (input.and frozen),ev] with y near evol <;>
    by_contra nh
  · have e:=evol.2.1
    change (d₁-d₂)*(pd 0 f y-P y*pd 1 f y-Q y*pd 2 f y)=_ at e
    rw [near.self_of_nhds.2,near.self_of_nhds.1.2.1] at e
    have time : pd 0 f y≠0 := by
      intro h;rw [h] at e
      apply (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr d32))
        (div_ne_zero (Real.exp_ne_zero (-u y-v y)) (Real.exp_ne_zero (v y)))) nh)
      simpa using e.symm
    apply nh;apply one_axis_zero_hessian (Or.inl (rfl : (1:Fin 3)=1)) (near.mono fun _ h=>h.1.1.1.1.1) (near.mono fun _ h=>h.1.1.1.1.2.1)
    refine active_frozen_axis (i:=1) (j:=2) (a:=a) (b:=v) (S:=P) (T:=Q) (d₂:=d₂) p₁.ne' d31 ?_ time
    filter_upwards [near] with t h
    obtain ⟨⟨⟨⟨⟨us,vs,ps,qs,si,tj,_⟩,pa⟩,qa⟩,d⟩,fr⟩:=h
    exact ⟨us.neg.sub vs,vs,ps,qs,si,tj,pa,qa,d,fr⟩
  · have e:=evol.2.2.1
    change (d₁-d₂)*(pd 0 g y-P y*pd 1 g y-Q y*pd 2 g y)=_ at e
    rw [near.self_of_nhds.1.2.2.1,near.self_of_nhds.2] at e
    have time : pd 0 g y≠0 := by
      intro h;rw [h] at e
      apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (sub_ne_zero.mpr d31))
        (div_ne_zero (Real.exp_ne_zero (v y)) (Real.exp_ne_zero (-u y-v y)))) nh)
      simpa using e.symm
    apply nh;apply one_axis_zero_hessian (Or.inr (rfl : (2:Fin 3)=2)) (near.mono fun _ h=>h.1.1.1.1.1) (near.mono fun _ h=>h.1.1.1.1.2.1)
    have swap:=active_frozen_axis (i:=2) (j:=1) (a:=v) (b:=a) (T:=P) (d₂:=d₁) p₂.ne' d32 (z:=y) (S:=Q)
    apply Filter.Eventually.mono (swap _ time) (fun _ h=>h.symm)
    filter_upwards [near] with t h
    obtain ⟨⟨⟨⟨⟨us,vs,ps,qs,si,tj,_⟩,pa⟩,qa⟩,d⟩,fr⟩:=h
    exact ⟨vs,us.neg.sub vs,qs,ps,tj,si,qa,pa,exchange_directional_laws d,fr⟩
end
end Ericksen.OneTwist
