import Ericksen.PoleCoframePullback
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Spatial curl of any analytic physical multiple of either inverse row.
The physical coordinate is differentiated twice, so this identity uses
the inverse chart itself as well as its first derivative. -/
theorem pole_weighted_row_curl {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (chart : centeredPoleChart L t X n i j p e f g h T K) (m : Fin 3) (al : AnalyticAt ℝ (L m) p)
    {F : V → ℝ} (af : AnalyticAt ℝ F p) :
    ∀ᶠ z in 𝓝 (K p),let y:=K.symm z
      let a:=poleInverseRow L K i z
      let b:=poleInverseRow L K j z
      let c:=poleInverseRow L K m z
      poleCurl (fun k x=>F (K.symm x)*poleInverseRow L K m x k) z=
        (netD L i F y+F y*netD L i (L m) y)*poleWedge a c+
        (netD L j F y+F y*netD L j (L m) y)*poleWedge b c := by
  let H:=netLapse L m
  let P:=fun y=>F y*H y
  let Q:=poleCoordinate K.symm m
  have ah : AnalyticAt ℝ H p:=al.rexp'
  have ap : AnalyticAt ℝ P p:=af.mul ah
  have back:=chart.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using back.continuousAt.tendsto
  have cols : ∀ᶠ z in 𝓝 (K p),∀ k : Fin 2,nullInverseColumn K k.succ z m=pd k.succ Q z :=
    back.eventually_analyticAt.mono fun z h k=>pole_coordinate_column h m k.succ
  filter_upwards [pole_spatial_chain ij ni nj chart ap,cols.eventually_nhds,back.eventually_analyticAt,
    lim.eventually (ap.eventually_analyticAt.and (af.eventually_analyticAt.and al.eventually_analyticAt))] with z chain near az data
  intro y a b c
  have eq (k : Fin 2) : (fun x=>F (K.symm x)*poleInverseRow L K m x k) =ᶠ[𝓝 z] (fun x=>(P ∘ K.symm) x*pd k.succ Q x) := by
    filter_upwards [near] with x col
    dsimp [P,H,poleInverseRow];rw [col];ring
  have aq : AnalyticAt ℝ Q z:=((ContinuousLinearMap.proj m : V →L[ℝ] ℝ).analyticAt _).comp az
  have jet (u : Fin 3) : netD L u P y=H y*(netD L u F y+F y*netD L u (L m) y) := by
    have prod:=net_rate_mul (netFrameField L u) data.2.1.differentiableAt data.2.2.rexp'.differentiableAt
    change netD L u P y=netD L u F y*H y+F y*netD L u H y at prod
    rw [prod,show netD L u H y=_ from net_lapse_first u m data.2.2.differentiableAt];ring
  rw [pole_curl_congr eq,pole_curl_coordinate (data.1.comp az) aq]
  have c0:=near.self_of_nhds (0:Fin 2)
  have c1:=near.self_of_nhds (1:Fin 2)
  change nullInverseColumn K 1 z m=pd 1 Q z at c0
  change nullInverseColumn K 2 z m=pd 2 Q z at c1
  rw [←c0,←c1,show pd 1 (P ∘ K.symm) z=_ from chain 0,show pd 2 (P ∘ K.symm) z=_ from chain 1]
  change (netD L i P y*a 0+netD L j P y*b 0)*_-(netD L i P y*a 1+netD L j P y*b 1)*_=_
  rw [jet,jet];unfold poleWedge
  rw [show c 0=H y*nullInverseColumn K 1 z m from rfl,show c 1=H y*nullInverseColumn K 2 z m from rfl];ring

/-- The two signed structure equations, with an arbitrary analytic
coefficient on each row, in the actual developed Cartesian coordinates. -/
theorem pole_scaled_structure {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (chart : centeredPoleChart L t X n i j p e f g h T K) (ai : AnalyticAt ℝ (L i) p) (aj : AnalyticAt ℝ (L j) p)
    {F G : V → ℝ} (af : AnalyticAt ℝ F p) (ag : AnalyticAt ℝ G p) :
    ∀ᶠ z in 𝓝 (K p),let y:=K.symm z
      poleCurl (fun k x=>F (K.symm x)*poleInverseRow L K i x k) z= -(e*g)*(netD L j F y+F y*netD L j (L i) y) ∧
      poleCurl (fun k x=>G (K.symm x)*poleInverseRow L K j x k) z= (e*g)*(netD L i G y+G y*netD L i (L j) y) := by
  filter_upwards [pole_weighted_row_curl ij ni nj chart i ai af,pole_weighted_row_curl ij ni nj chart j aj ag,
    pole_coframe_area chart] with z r s area
  intro y
  have zero (v : Fin 2 → ℝ) : poleWedge v v=0 := by unfold poleWedge;ring
  have rev (a b : Fin 2 → ℝ) : poleWedge b a= -poleWedge a b := by unfold poleWedge;ring
  dsimp only at r s
  rw [zero,rev (poleInverseRow L K i z),area] at r
  rw [zero,area] at s
  constructor <;> dsimp only [y] <;> first | (rw [r];ring) | (rw [s];ring)

end
end Ericksen.OneTwist
