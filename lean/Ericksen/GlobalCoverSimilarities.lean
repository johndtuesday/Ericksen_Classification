import Ericksen.DevelopedConstantRate
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The vertical clock column is the actual common material field on the
physical germ. It has unit reading in all three material clocks. -/
theorem physical_vertical_clock {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X γ i o)
    ∀ᶠ z in 𝓝 0,fderiv ℝ C z (basisVector 2)=X (C z) := by
  filter_upwards [physical_material_cover_derivative inj net law] with z h
  ext i
  rw [h]
  have one : principalCoverRead i (basisVector 2)=1 := by
    fin_cases i <;> simp +decide [principalCoverRead,basisVector]
  rw [one,mul_one]

/-- The image of the vertical clock is one fixed Euclidean similarity
everywhere once its affine local expression is known on the physical germ. -/
theorem global_developed_vertical_field {C G : V → V} (c : Chart) {o : V} (mark : o=c.base.coords)
    {X : V → V} {a : ℝ} (g : Generator a) (base : Tendsto C (𝓝 0) (𝓝 o))
    (smooth : ∀ z,AnalyticAt ℝ C z) (analytic : ∀ z,AnalyticAt ℝ G z)
    (matchG : G =ᶠ[𝓝 0] (placed c ∘ C))
    (clock : ∀ᶠ z in 𝓝 0,fderiv ℝ C z (basisVector 2)=X (C z))
    (localG : ∀ᶠ y in 𝓝 o,fderiv ℝ (placed c) y (X y)=g.field (placed c y)) :
    ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z) := by
  have inSource : c.source∈𝓝 o:=mark ▸ c.openSource.mem_nhds c.hasBase
  have agree : (fun z=>fderiv ℝ G z (basisVector 2)) =ᶠ[𝓝 0] (fun z=>g.field (G z)) := by
    filter_upwards [matchG,matchG.fderiv (𝕜:=ℝ),clock,base.eventually localG,base inSource] with z h dh hc hg mem
    have reg : DifferentiableAt ℝ (placed c) (C z):=(c.smooth.contDiffAt (c.openSource.mem_nhds mem)).differentiableAt (by decide : (1 : WithTop ℕ∞)≤∞)
    change fderiv ℝ G z _=g.field (G z)
    rw [dh,fderiv_comp z reg (smooth z).differentiableAt,ContinuousLinearMap.comp_apply,hc,h];exact hg
  have left : AnalyticOnNhd ℝ (fun z=>fderiv ℝ G z (basisVector 2)) univ := fun z _=>
    ((ContinuousLinearMap.apply ℝ V (basisVector 2)).analyticAt _).comp (analytic z).fderiv
  have right : AnalyticOnNhd ℝ (fun z=>g.field (G z)) univ:=fun z _=>
    ((analyticAt_const (v:=a) |>.smul (analytic z)).add ((g.rotation.analyticAt _).comp (analytic z))).add (analyticAt_const (v:=g.translation))
  exact congrFun (left.eq_of_eventuallyEq right agree)

/-- Pair of fixed global similarity generators for the two specified
analytic developments. The rates use the manuscript convention −γ.
Every finite vertical line is an integral curve of its same generator. -/
theorem physical_cover_generators {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (A B : V → V) (a : ∀ z,AnalyticAt ℝ A z) (b : ∀ z,AnalyticAt ℝ B z)
    (ea : A =ᶠ[𝓝 0] (placed F ∘ materialCoverMap F.base.coords (X F.base.coords) (fun i=>netAxisRate L X γ i F.base.coords)))
    (eb : B =ᶠ[𝓝 0] (placed J ∘ materialCoverMap F.base.coords (X F.base.coords) (fun i=>netAxisRate L X γ i F.base.coords))) :
    ∃ r s : Generator (-γ),∀ z,fderiv ℝ A z (basisVector 2)=r.field (A z) ∧
      fderiv ℝ B z (basisVector 2)=s.field (B z) := by
  let o:=F.base.coords
  have data:=law.and net.2.2.2
  obtain ⟨r,hr⟩:=develop_local_metric_rate F X L (fun _=>1) γ (data.mono fun y h=>
    ⟨h.1.1,h.1.2 _ (Or.inl rfl),fun u v=>(h.2.2.2.2 u v).1⟩)
  have jb:=net.2.1
  obtain ⟨s,hs⟩:=develop_local_metric_rate J X L (fun i=>(d i)⁻¹) γ (jb.symm ▸ data.mono fun y h=>
    ⟨h.1.1,h.1.2 _ (Or.inr rfl),fun u v=>(h.2.2.2.2 u v).2⟩)
  have cm:=material_cover_regular o (X o) (fun i=>netAxisRate L X γ i o)
  have base:=cm.2 ▸ (cm.1 0).continuousAt.tendsto
  have clock:=physical_vertical_clock inj net law
  exact ⟨r,s,fun z=>⟨global_developed_vertical_field F rfl r base cm.1 a ea clock hr z,
    global_developed_vertical_field J jb.symm s base cm.1 b eb clock (jb ▸ hs) z⟩⟩

/-- Euclidean orbit equation on an entire signed vertical line through
any cover point. The initial value is the developed point itself. -/
theorem cover_line_orbit {a : ℝ} (g : Generator a) (G : V → V) (an : ∀ z,AnalyticAt ℝ G z)
    (field : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (z : V) :
    (G (z+(0:ℝ) • basisVector 2)=G z) ∧ ∀ t : ℝ,HasDerivAt
      (fun s : ℝ=>G (z+s • basisVector 2)) (g.field (G (z+t • basisVector 2))) t := by
  refine ⟨by simp,fun t=>?_⟩
  rw [← field]
  exact (an _).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const (basisVector 2)).const_add z)

/-- No developed point is a zero of its generator, since the differential
is injective and the material clock vector is nonzero. -/
theorem cover_similarity_nonvanishing {a : ℝ} (g : Generator a) (G : V → V) (z : V)
    (inj : Function.Injective (fderiv ℝ G z)) (h : fderiv ℝ G z (basisVector 2)=g.field (G z)) :
    g.field (G z)≠0 := by
  intro zero
  have hv : basisVector 2=(0:V):=inj ((h.trans zero).trans (map_zero _).symm)
  have val:=congrFun hv (2:Fin 3)
  simp [basisVector] at val
end
end Ericksen.OneTwist
