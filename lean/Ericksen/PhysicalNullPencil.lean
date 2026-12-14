import Ericksen.NullConnectionVariation
import Ericksen.PhysicalDevelopedCodazzi
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The same physical chart and the same potential satisfy (N2) and (N3),
with U the vertical component of the actual first pencil variation. -/
theorem physical_null_pencil_potential {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let t:=fun i=>d i-d 1
    let m:= -(t 0)⁻¹;let n:= -(t 2)⁻¹;let ν:=(m-n)^2/4
    ∃ (Z : V → ℝ) (K : PartialHomeomorph V V),isMovingMiddlePoleChart L t F.base.coords Z K ∧
      let q:=K F.base.coords;let M:=nullPencilVariation L t K;let B:=developedNullShape L t K
      ∃ (w : V → ℝ) (k : ℝ → ℝ) (P Q : ℝ × ℝ → ℝ),AnalyticAt ℝ w q ∧ AnalyticAt ℝ k (q 0) ∧
        AnalyticAt ℝ P (q 0,q 2) ∧ AnalyticAt ℝ Q (q 0,q 1) ∧ (∀ s,P (s,q 2)=0) ∧ 0<ν ∧
        (∀ᶠ u : V × ℝ in 𝓝 (q,0),let g:=fun i j=>nullPencilMetric L t K i j u.1 u.2
          t 0+u.2≠0 ∧ t 2+u.2≠0 ∧ g 1 1*g 2 2-(g 1 2)^2<0) ∧
        (∀ y i j,HasDerivAt (nullPencilMetric L t K i j y) (M i j y) 0) ∧
        (∀ᶠ y in 𝓝 q,∀ i : Fin 3,i≠0 → HasDerivAt (nullPencilGamma L t K i y) (pd i (M 2 2) y/2) 0) ∧
        ∀ᶠ y in 𝓝 q,pd 1 (pd 1 w) y=B 1 1 y ∧ pd 2 (pd 1 w) y=B 1 2 y ∧ pd 2 (pd 2 w) y=B 2 2 y ∧
          nullMaterialVelocity K (netLapse L 1) y=nullVelocityX w y+k (y 0) ∧ nullMaterialVelocity K Z y=nullVelocityZ w y ∧
          w y=k (y 0)*y 2/y 1+P (y 0,y 2)/Real.sqrt (y 1)+Q (y 0,y 1) ∧
          M 1 2 y=(m+n)/2 ∧ M 2 2 y≠0 ∧ M 1 1 y*M 2 2 y=ν ∧
          (M 2 2 y)^2*pd 1 (pd 1 w) y=ν*pd 2 (pd 2 w) y := by
  intro t m n ν
  obtain ⟨Z,K,ch,w,k,P,Q,aw,ak,aP,aQ,anchor,normal⟩:=physical_null_transport_normal_form rate pos inj lo hi net law initial coupled
  have diff : -(t 0)⁻¹≠ -(t 2)⁻¹ := by
    intro h;have e:=inv_injective (neg_injective h)
    exact inj.ne (show (0:Fin 3)≠2 by decide) (sub_left_inj.mp e)
  obtain ⟨pv,rows⟩:=null_developed_spectral_rows ch diff
  have ord := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have reg := (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  have nz₀ : t 0≠0 := sub_ne_zero.mpr hi.ne'
  have nz₂ : t 2≠0 := sub_ne_zero.mpr lo.ne
  refine ⟨Z,K,ch,w,k,P,Q,aw,ak,aP,aQ,anchor,pv,null_pencil_regular_neighborhood ch reg nz₀ nz₂,
    fun y i j=>null_pencil_metric_derivative L K nz₀ nz₂ i j y,
    null_pencil_connection_derivative ch reg nz₀ nz₂,?_⟩
  filter_upwards [normal,rows] with y val spec
  obtain ⟨xx,xz,zz,u,v,shape⟩:=val
  exact ⟨xx,xz,zz,u,v,shape,spec.1,spec.2.1,spec.2.2.1,by rw [xx,zz];exact spec.2.2.2.2⟩

end
end Ericksen.OneTwist
