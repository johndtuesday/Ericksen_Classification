import Ericksen.PoleCoframeAlgebra
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Spatial exterior derivative evaluated in the positive radius-height order. -/
def poleCurl (a : Fin 2 → V → ℝ) (z : V) := pd 1 (a 1) z-pd 2 (a 0) z

/-- A weighted coordinate differential has curl dG ∧ dQ. The coordinate
Q can itself be nonlinear; its two mixed second derivatives cancel. -/
theorem pole_curl_coordinate {G Q : V → ℝ} {z : V} (ag : AnalyticAt ℝ G z) (aq : AnalyticAt ℝ Q z) :
    poleCurl (fun k y=>G y*pd k.succ Q y) z=pd 1 G z*pd 2 Q z-pd 2 G z*pd 1 Q z := by
  unfold poleCurl
  change pd 1 (fun y=>G y*pd 2 Q y) z-pd 2 (fun y=>G y*pd 1 Q y) z=_
  rw [(null_partial_rules ag.differentiableAt (null_partial_analytic aq 2).differentiableAt 1).2.2,
    (null_partial_rules ag.differentiableAt (null_partial_analytic aq 1).differentiableAt 2).2.2,
    pd_commute aq.contDiffAt 1 2];ring

/-- Agreement of both components on a germ preserves its spatial curl. -/
theorem pole_curl_congr {a b : Fin 2 → V → ℝ} {z : V}
    (eq : ∀ k,a k =ᶠ[𝓝 z] b k) : poleCurl a z=poleCurl b z := by
  unfold poleCurl;rw [pd_congr (eq 1),pd_congr (eq 0)]

/-- The actual oriented area factor of the two developed inverse coframe
rows is constant, with its sign fixed even on a split leaf. -/
theorem pole_coframe_area {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ z in 𝓝 (K p),poleWedge (poleInverseRow L K i z) (poleInverseRow L K j z)=e*g := by
  have measured:=pole_measured_inverse_rows chart
  obtain ⟨_,src,_,back,se,_,_,_,_,_,time,rows⟩:=chart
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  filter_upwards [measured,lim.eventually (rows.and (((continuous_apply n).continuousAt (x:=p)).tendsto.eventually time))] with z pair data
  let y:=K.symm z
  have norm : t i*(netLapseForm L n i y)^2+t j*(netLapseForm L n j y)^2=e*h (y n)^2 := data.1.2.1
  have nh:=data.2.1.ne'
  have unit : t i*(poleLapseComponent L n i e h y)^2+t j*(poleLapseComponent L n j e h y)^2=e := by
    unfold poleLapseComponent
    rw [div_pow,div_pow,mul_pow,se,one_mul];field_simp [show h (y n)≠0 from nh];exact norm
  rw [pair.1,pair.2.1]
  dsimp [poleWedge]
  dsimp only [y] at unit
  linear_combination g*unit

/-- The chain rule on a spatial inverse column uses only its two principal
tangent components. The vanishing normal component comes from the chart. -/
theorem pole_spatial_chain {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (chart : centeredPoleChart L t X n i j p e f g h T K) {P : V → ℝ} (an : AnalyticAt ℝ P p) :
    ∀ᶠ z in 𝓝 (K p),∀ k : Fin 2,pd k.succ (P ∘ K.symm) z=
      netD L i P (K.symm z)*poleInverseRow L K i z k+netD L j P (K.symm z)*poleInverseRow L K j z k := by
  have back:=chart.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using back.continuousAt.tendsto
  filter_upwards [centered_pole_inverse_tangents chart,back.eventually_analyticAt,lim.eventually an.eventually_analyticAt] with z inv az ap
  intro k
  have col:=inv.2 (basisVector k.succ) (by simp [basisVector,Ne.symm (Fin.succ_ne_zero k)])
  unfold pd
  rw [fderiv_comp z ap.differentiableAt az.differentiableAt]
  change fderiv ℝ P (K.symm z) (nullInverseColumn K k.succ z)=_
  rw [pole_tangent_read n i j ij ni nj P (K.symm z) (nullInverseColumn K k.succ z) col.1,net_pd_from_frame L i,net_pd_from_frame L j]
  unfold poleInverseRow;ring

end
end Ericksen.OneTwist
