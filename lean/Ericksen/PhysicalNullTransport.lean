import Ericksen.DevelopedNullShape
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The two ordinary spatial curls of the pulled-back physical covariant
shape vanish in the specified developing chart. -/
def developedShapeClosed (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V) (p : V) : Prop :=
  let B := developedNullShape L t K
  pd 2 (B 1 1) =ᶠ[𝓝 (K p)] pd 1 (B 1 2) ∧ pd 2 (B 1 2) =ᶠ[𝓝 (K p)] pd 1 (B 2 2)

/-- A single analytic potential realizes the actual shape and both
material velocities, and has the separated form (N2) throughout the
image germ, with both profiles analytic in their two variables. -/
def physicalNullTransport (L : Fin 3 → V → ℝ) (t p : V) (Z : V → ℝ) (K : PartialHomeomorph V V) : Prop :=
  let q := K p
  let B := developedNullShape L t K
  ∃ (w : V → ℝ) (d : ℝ → ℝ) (F G : ℝ × ℝ → ℝ),
    AnalyticAt ℝ w q ∧ AnalyticAt ℝ d (q 0) ∧ AnalyticAt ℝ F (q 0,q 2) ∧ AnalyticAt ℝ G (q 0,q 1) ∧
    (∀ s,F (s,q 2)=0) ∧ ∀ᶠ y in 𝓝 q,
      pd 1 (pd 1 w) y=B 1 1 y ∧ pd 2 (pd 1 w) y=B 1 2 y ∧ pd 2 (pd 2 w) y=B 2 2 y ∧
      nullMaterialVelocity K (netLapse L 1) y=nullVelocityX w y+d (y 0) ∧
      nullMaterialVelocity K Z y=nullVelocityZ w y ∧ w y=d (y 0)*y 2/y 1+F (y 0,y 2)/Real.sqrt (y 1)+G (y 0,y 1)

/-- For a specified physical chart the two ordinary Codazzi curls suffice
for the full analytic (N2) potential. Both the strain equation and the
area equation are derived from the measured chart and net. -/
theorem physical_null_transport_of_closed {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {t : V} {K : PartialHomeomorph V V} {Z : V → ℝ} (net : physicalPrincipalNet f F J L)
    (reg : ∀ i,AnalyticAt ℝ (L i) F.base.coords)
    (chart : isMovingMiddlePoleChart L t F.base.coords Z K) (closed : developedShapeClosed L t K F.base.coords) :
    physicalNullTransport L t F.base.coords Z K := by
  let p := F.base.coords
  obtain ⟨placed,src,forward,back,⟨c,hc,density⟩,metric⟩ := chart
  have reg' (i) : AnalyticAt ℝ (L i) (K.symm (K p)) := by rw [K.left_inv src];exact reg i
  have shape (i j) := developed_null_shape_analytic (t:=t) reg' back i j
  have az : AnalyticAt ℝ Z p := by
    have e := ((ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).analyticAt (K p)).comp forward
    rw [placed] at e;exact e
  have area := physical_null_area_transport net hc placed src forward back density
  have st := developed_null_strain placed src reg az back metric
  obtain ⟨w,k,aw,ak,j⟩ := null_velocity_gauge (shape 1 1) (shape 1 2) (shape 2 2) area.2.1 area.2.2.1
    closed.1 closed.2 st
  have pos : 0<K p 1 := by rw [placed];exact Real.exp_pos _
  have eq := null_normalized_transport aw ak pos (j.mono fun _ h=>h.2.2.2) area.2.2.2
  obtain ⟨P,Q,aP,aQ,anchor,rep⟩ := null_joint_transport_potential aw ak pos eq
  refine ⟨w,k,P,Q,aw,ak,aP,aQ,anchor,?_⟩
  filter_upwards [j,rep] with y h val
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,val⟩

/-- At either normalized similarity rate the fully coupled physical net
supplies a jointly analytic developing chart. In that same chart the
ordinary Codazzi curls are sufficient for the analytic normal form (N2). -/
theorem physical_null_transport_reduction {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let t := fun i=>d i-d 1
    ∃ (Z : V → ℝ) (K : PartialHomeomorph V V),isMovingMiddlePoleChart L t F.base.coords Z K ∧
      (developedShapeClosed L t K F.base.coords → physicalNullTransport L t F.base.coords Z K) := by
  intro t
  obtain ⟨Z,K,chart⟩ := physical_moving_null_pole rate pos inj lo hi net law initial coupled
  have ord := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  exact ⟨Z,K,chart,physical_null_transport_of_closed net (physical_net_chart_analytic pos inj net ord).self_of_nhds.1 chart⟩

end
end Ericksen.OneTwist
