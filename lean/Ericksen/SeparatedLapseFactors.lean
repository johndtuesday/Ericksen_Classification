import Ericksen.FrozenPairShearWeights
namespace Ericksen.OneTwist
open Filter Topology Matrix Metric Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A constant weighted shear and a shift independent of coordinate i
force its logarithmic length to be independent of i wherever the
transverse derivative of that shift is nonzero. -/
theorem frozen_length_partial {a S : V → ℝ} {z : V} {i j : Fin 3}
    (da : DifferentiableAt ℝ a z) (ss : ContDiffAt ℝ 2 S z) (nz : pd j S z≠0)
    (indep : pd i S =ᶠ[𝓝 z] fun _=>0) {k : ℝ}
    (frozen : (fun y=>Real.exp (a y)^4*pd j S y) =ᶠ[𝓝 z] fun _=>k) : pd i a z=0 := by
  have zero : pd i (fun y=>Real.exp (a y)^4*pd j S y) z=0 := by simpa [pd] using pd_congr frozen i
  have off : pd i (pd j S) z=0 := by
    rw [show pd i (pd j S) z=pd j (pd i S) z from leaf_jet_symmetric ss i j]
    simpa [pd] using pd_congr indep j
  rw [leaf_power_shear_partial da ss,off,zero_add] at zero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (Real.exp_ne_zero _)))).resolve_left (mul_ne_zero (by norm_num) nz)

/-- Under the two spatial independences the mixed covariant lapse
Hessian is precisely 3N (log A)ᵧ (log B)ₓ. -/
theorem separated_lapse_mixed {u v : V → ℝ} {z : V} (su : ContDiffAt ℝ ∞ u z) (sv : ContDiffAt ℝ ∞ v z)
    (ax : pd 1 (fun y=> -u y-v y) =ᶠ[𝓝 z] fun _=>0) (byz : pd 2 v =ᶠ[𝓝 z] fun _=>0) :
    pairLapseHessian u v 1 1 z 0 1=3*Real.exp (u z)*pd 2 (fun y=> -u y-v y) z*pd 1 v z := by
  let a:=fun y=> -u y-v y
  have sa : ContDiffAt ℝ ∞ a z:=su.neg.sub sv
  have hu:=horizontal_lapse_hessians (z:=z) (su.of_le (by decide)) (sa.differentiableAt (by decide))
    (sv.differentiableAt (by decide)) one_ne_zero one_ne_zero
  have ux : pd 1 u =ᶠ[𝓝 z] fun x=> -pd 1 v x := by
    filter_upwards [ax,(show ContDiffAt ℝ 2 u z from su.of_le (by decide)).eventually (by norm_num),
      (show ContDiffAt ℝ 2 v z from sv.of_le (by decide)).eventually (by norm_num)] with x h us vs
    have eq:=(first_leaf_log_partials us vs 1).1;rw [h] at eq;linarith
  have xy : pd 1 (pd 2 u) z=0 := by
    rw [pd_commute su 1 2,pd_congr ux 2]
    have dv:=(pd_smooth sv 1).differentiableAt (by decide)
    have d : pd 2 (fun x=> -pd 1 v x) z= -pd 2 (pd 1 v) z := DFunLike.congr_fun dv.hasFDerivAt.neg.fderiv (basisVector 2)
    rw [d,pd_commute sv 2 1,show pd 1 (pd 2 v) z=0 by simpa [pd] using pd_congr byz 1,neg_zero]
  have ay:=(first_leaf_log_partials (su.of_le (by decide)) (sv.of_le (by decide)) 2).1
  change pd 2 a z=_ at ay
  rw [byz.self_of_nhds,sub_zero] at ay
  change pairLapseHessian u v 1 1 z 0 1=3*Real.exp (u z)*pd 2 a z*pd 1 v z
  change horizontalHessian (fun y=>1*Real.exp (2*a y)) (fun y=>1*Real.exp (2*v y)) (fun y=>Real.exp (u y)) z 0 1=_
  rw [hu.2.2,xy,ux.self_of_nhds,ay];ring

/-- The nonfreezing reduction at the start of D.2, through the
zero-product conclusion. It holds on a neighborhood whenever both
twists survive at the mark and the mixed lapse Hessian vanishes locally. -/
theorem mixed_zero_separates_lengths {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (ne : d₁≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0)
    (mixed : ∀ᶠ y in 𝓝 F.base.coords,pairLapseHessian u v 1 1 y 0 1=0) :
    let a:=fun y=> -u y-v y
    ∀ᶠ y in 𝓝 F.base.coords,pd 1 a y=0 ∧ pd 2 v y=0 ∧ pd 2 a y*pd 1 v y=0 := by
  let a:=fun y=> -u y-v y
  have consts:=mixed_zero_freezes_shears base p₁ p₂ p₃ ne law p q mixed
  obtain ⟨_,_,sp,sq,_,_,_⟩:=law.self_of_nhds
  have ind : ∀ᶠ y in 𝓝 F.base.coords,pd 1 a y=0 ∧ pd 2 v y=0 := by
    filter_upwards [eventually_eventually_nhds.mpr consts,eventually_eventually_nhds.mpr law,
      (pd_smooth sp 2).continuousAt.eventually_ne p,(pd_smooth sq 1).continuousAt.eventually_ne q] with y co l py qx
    obtain ⟨u',v',p',q',_,_,_⟩:=l.self_of_nhds
    exact ⟨frozen_length_partial ((u'.neg.sub v').differentiableAt (by decide)) (p'.of_le (by decide)) py
      (l.mono fun _ h=>h.2.2.2.2.1) (co.mono fun _ h=>h.1),
      frozen_length_partial (v'.differentiableAt (by decide)) (q'.of_le (by decide)) qx
      (l.mono fun _ h=>h.2.2.2.2.2.1) (co.mono fun _ h=>h.2)⟩
  filter_upwards [eventually_eventually_nhds.mpr ind,law,mixed] with y idx l zero
  have eq:=separated_lapse_mixed l.1 l.2.1 (idx.mono fun _ h=>h.1) (idx.mono fun _ h=>h.2)
  rw [zero,mul_assoc (3*Real.exp (u y))] at eq
  exact ⟨idx.self_of_nhds.1,idx.self_of_nhds.2,(mul_eq_zero.mp eq.symm).resolve_left (by positivity)⟩
end
end Ericksen.OneTwist
