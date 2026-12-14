import Ericksen.TranslationNetPotential

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- Two translations in the original placements force each off-diagonal
work to vanish. Neither a choice of signs for the speeds nor full coupling
is needed for this implication. -/
theorem paired_translation_works_zero {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y) (t s : V)
    (a : ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed F) y (X y)=t)
    (b : ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed J) y (X y)=s) (i j : Fin 3) (ne : i≠j) :
    netSimilarityWork L X i j F.base.coords=0 := by
  let o:=F.base.coords
  let w:V:=fun k=>(d k)⁻¹
  have wi : Function.Injective w:=inv_injective.comp inj
  have h:=net.2.2.2
  have reg (k : Fin 3) : DifferentiableAt ℝ (L k) o:=(h.self_of_nhds.1 k).differentiableAt (by decide)
  have dx:=law.self_of_nhds.1
  have dm (k : Fin 3) : DifferentiableAt ℝ (netAxisMomentum L X k) o :=
    ((reg k).const_mul 2).exp.mul (differentiableAt_pi.mp dx k)
  have one:=translation_net_closed F L X (fun _=>1) t dm a (h.mono fun _ v u e=>(v.2.2.2 u e).1) i j
  have jb:=net.2.1
  have two:=translation_net_closed J L X w s (jb.symm ▸ dm) (jb.symm ▸ b)
    (jb.symm ▸ h.mono fun _ v u e=>(v.2.2.2 u e).2) i j
  rw [jb] at two
  simp only [one_mul] at one
  rw [←one] at two
  have zero:= (sub_ne_zero.mpr (wi.ne ne.symm))
  have van : pd i (netAxisMomentum L X j) o=0:= (mul_eq_zero.mp (show
    (w j-w i)*pd i (netAxisMomentum L X j) o=0 by dsimp only [o];linear_combination two)).resolve_left zero
  rw [net_momentum_cross reg wi law.self_of_nhds ne] at van
  have prod : X o j*pd i (L j) o=0 := by
    apply (mul_eq_zero.mp (show (2*Real.exp (2*L j o))*(X o j*pd i (L j) o)=0 by linarith only [van])).resolve_left
    positivity
  change netD L i (L j) o * netSpeed L X j o=0
  rw [netD_eq,netSpeed]
  linear_combination Real.exp (-L i o)*netLapse L j o*prod

/-- At a single marked nonzero work at least one of the two Killing
generators selected on the physical placements has nonzero rotation. -/
theorem physical_killing_spin_at_work {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    {i j : Fin 3} (ne : i≠j) (work : netSimilarityWork L X i j F.base.coords≠0) :
    ∃ r s : Generator 0,(r.rotation≠0 ∨ s.rotation≠0) ∧
      (∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed F) y (X y)=r.field (placed F y)) ∧
      ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed J) y (X y)=s.field (placed J y) := by
  classical
  have data:=law.and net.2.2.2
  have gain (c : Chart) (w : V) (rows : ∀ᶠ y in 𝓝 c.base.coords,DifferentiableAt ℝ X y ∧
      netMetricRate L w X 0 y ∧ ∀ u v,Tilt.derivativeMetric (placed c) y u v=netMetric L w y u v) :
      ∃ g : Generator 0,∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y (X y)=g.field (placed c y) := by
    obtain ⟨g,hg⟩:=develop_local_metric_rate c X L w 0 rows
    refine ⟨⟨g.translation,g.rotation,g.skew⟩,?_⟩
    simpa only [Generator.field,neg_zero] using hg
  obtain ⟨r,hr⟩:=gain F _ (data.mono fun _ h=>⟨h.1.1,h.1.2 _ (Or.inl rfl),fun u v=>(h.2.2.2.2 u v).1⟩)
  have jb:=net.2.1
  obtain ⟨s,hs⟩:=gain J (fun i=>(d i)⁻¹) (by
    rw [jb];exact data.mono fun _ h=>⟨h.1.1,h.1.2 _ (Or.inr rfl),fun u v=>(h.2.2.2.2 u v).2⟩)
  rw [jb] at hs
  refine ⟨r,s,?_,hr,hs⟩
  by_contra! both
  apply work
  apply paired_translation_works_zero inj net law r.translation s.translation _ _ i j ne
  · simpa [Generator.field,both.1] using hr
  · simpa [Generator.field,both.2] using hs

end
end Ericksen.OneTwist
