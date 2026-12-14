import Ericksen.AdaptedTranslation
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

def QuotientEquilibrium.restrict {s U} (q : QuotientEquilibrium s U) {N : Set V}
    (op : IsOpen N) (sub : N⊆U) : QuotientEquilibrium s N where
  angle := q.angle
  shear := q.shear
  tilt := q.tilt
  pressure := q.pressure
  openSet := op
  speed := q.speed
  regular := fun x hx => q.regular x (sub hx)
  angleSmooth := fun x hx => q.angleSmooth x (sub hx)
  shearSmooth := fun x hx => q.shearSmooth x (sub hx)
  tiltSmooth := fun x hx => q.tiltSmooth x (sub hx)
  pressureSmooth := fun x hx => q.pressureSmooth x (sub hx)
  normalShear := fun x hx => q.normalShear x (sub hx)
  tangentShear := fun x hx => q.tangentShear x (sub hx)
  forward := fun x hx => q.forward x (sub hx)
  inverse := fun x hx => q.inverse x (sub hx)
  transverse := fun x hx => q.transverse x (sub hx)

theorem leading_independent_of_pressures (s : Profiles) (P Q z : ℝ) :
    (({s with P,Q} : Profiles).jet z).leading=(s.jet z).leading := rfl

/-- The regular varying-tilt argument on a physical chart in an adapted
normal form. Both longitudinal slopes and the transverse pressure are constructed. -/
theorem AdaptedTranslation.common_killing {c : Chart} {s : Profiles} (h : AdaptedTranslation c s)
    (inc : incompressible c) (v : V) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (speed : (along (normal h.θ) h.τ c.base.coords)^2+(along (tangent h.θ) h.τ c.base.coords)^2≠0)
    (good : ∀ᶠ x in 𝓝 c.base.coords,(s.jet (h.τ x)).leading≠0) :
    ∃ K : V → V, ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ along K h.τ x=0 ∧
      bracket axial K x=0 ∧ (∀ a : ℝ,K x≠a • axial x) ∧ rate (fderiv ℝ K x) 0 ∧
      kills (fun z v w => pulledMetric c ⟨z⟩ v w) K x := by
  obtain ⟨P,Q,U,q,m,θ,τ,_⟩ := h.physical_quotient inc v push
  obtain ⟨N,op,hn,sub,ok⟩ := BlockStress.near_of_eventually q.openSet m (good.and h.vertical)
  let a := q.restrict op sub
  have e : a.angle=h.θ := θ
  have t : a.tilt=h.τ := τ
  have sp : a.a c.base.coords^2+a.b c.base.coords^2≠0 := by simpa only [QuotientEquilibrium.a,QuotientEquilibrium.b,e,t] using speed
  obtain ⟨K,k⟩ := a.second_common_killing hn sp
    (fun x hx => by rw [t,leading_independent_of_pressures]; exact (ok x hx).1)
    (fun x hx => by rw [e,t]; exact (ok x hx).2)
  have metric : ∀ᶠ z in 𝓝 c.base.coords,∀ v w : V,pulledMetric c ⟨z⟩ v w=
      profileRuler h.θ h.τ (pullbackProfile s) z v w := by
    filter_upwards [h.shape,c.openSource.mem_nhds c.hasBase] with z hz src
    have df : DifferentiableAt ℝ (placed c) z := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).differentiableAt (by simp)
    intro v w; rw [← material_ruler,← hz]
    change dot ((jac (placed c) z).mulVec v) ((jac (placed c) z).mulVec w)=
      dot (((chartJac (placed c) z).transpose*chartJac (placed c) z).mulVec v) w
    rw [chartJac_eq df,← mulVec_mulVec]
    change dotProduct _ _=dotProduct _ _
    rw [dotProduct_mulVec,mulVec_transpose]
  refine ⟨K,?_⟩
  filter_upwards [k,eventually_eventually_nhds.mpr metric] with x hk eq
  rw [e,t] at hk
  refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.1,?_⟩
  intro v w
  have g : (fun z => pulledMetric c ⟨z⟩ v w) =ᶠ[𝓝 x] fun z => profileRuler h.θ h.τ (pullbackProfile s) z v w :=
    eq.mono fun z hz => hz v w
  have atx : ∀ u v,pulledMetric c ⟨x⟩ u v=profileRuler h.θ h.τ (pullbackProfile s) x u v := eq.self_of_nhds
  change along K (fun z => pulledMetric c ⟨z⟩ v w) x+pulledMetric c ⟨x⟩ _ w+pulledMetric c ⟨x⟩ v _=0
  rw [along_eq g,atx,atx]
  exact hk.2.2.2.2.2 v w

end
end Ericksen.Tilt
