import Ericksen.CommonInverseBall

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix OrbitPair

/-- Two based physical charts have the same marked material and spatial
points and agree as forward and inverse placement germs at those points. -/
structure ChartAgreement (c b : Chart) : Prop where
  base : c.base.coords=b.base.coords
  point : placed c c.base.coords=placed b b.base.coords
  forward : placed c =ᶠ[𝓝 b.base.coords] placed b
  inverse : inverseCoord c =ᶠ[𝓝 (placed b b.base.coords)] inverseCoord b

/-- Agreement of the inverses near the old spatial mark determines the
forward agreement by the local chart inverse identities. -/
theorem agreement_of_inverse {c b : Chart} (mark : placed c c.base.coords=placed b b.base.coords)
    (inv : inverseCoord c =ᶠ[𝓝 (placed b b.base.coords)] inverseCoord b) : ChartAgreement c b := by
  have bc : inverseCoord c (placed b b.base.coords)=c.base.coords :=
    mark ▸ congrArg Material.coords (c.leftInv _ c.hasBase)
  have bb : inverseCoord b (placed b b.base.coords)=b.base.coords :=congrArg Material.coords (b.leftInv _ b.hasBase)
  have base:=bc.symm.trans (inv.self_of_nhds.trans bb)
  have ct : ContinuousAt (placed b) b.base.coords := (b.smooth.contDiffAt (b.openSource.mem_nhds b.hasBase)).continuousAt
  have loc : placed b b.base.coords∈c.target:=mark ▸ c.mapsTo _ c.hasBase
  refine ⟨base,mark,?_,inv⟩
  filter_upwards [ct.tendsto.eventually (inv.and (c.openTarget.mem_nhds loc)),b.openSource.mem_nhds b.hasBase] with x h hx
  have eq:=h.1.trans (congrArg Material.coords (b.leftInv _ hx))
  exact (congrArg (placed c) eq).symm.trans (congrArg Current.coords (c.rightInv _ h.2))

/-- Cartesian divergence at a point depends only on the matrix-field germ. -/
theorem divergence_of_germ {A B : V → Mat} {x} (eq : A =ᶠ[𝓝 x] B) :
    divergence A x=divergence B x := by
  funext i; apply Finset.sum_congr rfl; intro j _
  have e:=eq.mono (fun z h => congrArg (fun M : Mat => M i j) h)
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) e) _

/-- Marked chart agreement transfers the actual spatial strain germ. -/
theorem ChartAgreement.strain {c b} (a : ChartAgreement c b) :
    spatialB c =ᶠ[𝓝 (placed b b.base.coords)] spatialB b := by
  have ct:=b.smoothInverse.contDiffAt (b.openTarget.mem_nhds (b.mapsTo _ b.hasBase))
  have back : Tendsto (inverseCoord b) (𝓝 (placed b b.base.coords)) (𝓝 b.base.coords) := by
    have ib : inverseCoord b (placed b b.base.coords)=b.base.coords:=congrArg Material.coords (b.leftInv _ b.hasBase)
    have cv : Tendsto (inverseCoord b) _ (𝓝 (inverseCoord b (placed b b.base.coords))) := ct.continuousAt.tendsto
    rwa [ib] at cv
  filter_upwards [a.inverse,back.eventually (eventually_eventually_nhds.mpr a.forward)] with y iy eq
  change placed c =ᶠ[𝓝 (inverseCoord b y)] placed b at eq
  have j : gradient c.place (inverseCoord b y)=gradient b.place (inverseCoord b y) :=
    congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) eq.fderiv_eq
  change gradient c.place (inverseCoord c y) * (gradient c.place (inverseCoord c y)).transpose=gradient b.place (inverseCoord b y) * (gradient b.place (inverseCoord b y)).transpose
  rw [iy,j]

/-- Local universal incompressible equilibrium transfers across the two
marked germs, retaining each trial energy and its actual pressure witness. -/
theorem ChartAgreement.equilibrium {c b} (a : ChartAgreement c b) (inc : incompressible b) :
    incompressible c := by
  obtain ⟨N,op,nb,_,vol⟩:=inc.1
  constructor
  · apply BlockStress.near_of_eventually c.openSource c.hasBase
    rw [a.base]
    filter_upwards [op.mem_nhds nb,eventually_eventually_nhds.mpr a.forward] with x hx eq
    change placed c =ᶠ[𝓝 x] placed b at eq
    change (jac (placed c) x).det=1
    have j : jac (placed c) x=jac (placed b) x := congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) eq.fderiv_eq
    rw [j]; exact vol x hx
  · intro Ω W o adm sm
    change tracePair (spatialB c (placed c c.base.coords))∈Ω at adm
    rw [a.point,a.strain.self_of_nhds] at adm
    obtain ⟨p,P,op',bp,_,h⟩:=inc.2 Ω W o adm sm
    refine ⟨p,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
    change ∀ᶠ y in 𝓝 (placed c c.base.coords),_
    rw [a.point]
    filter_upwards [op'.mem_nhds bp,eventually_eventually_nhds.mpr a.strain] with y hy eq
    change spatialB c =ᶠ[𝓝 y] spatialB b at eq
    have stress : elastic c W =ᶠ[𝓝 y] elastic b W := eq.mono fun z e => by simp only [elastic,e]
    rw [eq.self_of_nhds,divergence_of_germ stress]
    exact h y hy

/-- Marked generator intertwining transfers to a continuation of the physical chart. -/
theorem ChartAgreement.push {c b} (a : ChartAgreement c b) (s t : Generator 0)
    (h : ∀ᶠ x in 𝓝 b.base.coords,fderiv ℝ (placed b) x (s.field x)=t.field (placed b x)) :
    ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x) := by
  rw [a.base]
  filter_upwards [eventually_eventually_nhds.mpr a.forward,h] with x eq law
  change placed c =ᶠ[𝓝 x] placed b at eq
  rw [eq.fderiv_eq,eq.self_of_nhds,law]

/-- A marked pressure force slope is determined by the placement germ. -/
theorem forceSlope_of_germ {f h : V → V} {x} (eq : f =ᶠ[𝓝 x] h) (s : Generator 0) :
    forceSlope f s x=forceSlope h s x := by
  have gram : pullMetric f =ᶠ[𝓝 x] pullMetric h := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with z ez
    change f =ᶠ[𝓝 z] h at ez
    have j : chartJac f z=chartJac h z:=by
      ext i j
      have comp:=ez.mono fun w h => congrFun h i
      exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) comp) _
    simp only [pullMetric,j]
  simp only [forceSlope,divergence_of_germ gram]

end
end Ericksen.Plane
