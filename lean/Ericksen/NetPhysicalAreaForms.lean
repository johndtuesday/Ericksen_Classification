import Ericksen.NetAreaParameters
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The three squared spatial Lamé lengths from the constant axial length and the planar profile. -/
theorem fixed_net_squared_lengths {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (four : netFourZero L F.base.coords) :
    let axial:=Real.exp (L 0 F.base.coords)
    ∀ᶠ x in 𝓝 F.base.coords,let w:=Real.exp (-2*L 1 x)
      Real.exp (2*L 0 x)=axial^2 ∧ Real.exp (2*L 1 x)=w⁻¹ ∧ Real.exp (2*L 2 x)=w/axial^2 := by
  intro axial
  filter_upwards [fixed_net_axial_length net four,net.2.2.2] with x ⟨val,_⟩ data
  intro w
  have sq (a : ℝ) : Real.exp (2*a)=Real.exp a^2 :=by rw [two_mul,Real.exp_add,pow_two]
  have vol:=data.2.1
  rw [Fin.sum_univ_three,val] at vol
  refine ⟨by rw [val,sq],by simp [w,neg_mul,Real.exp_neg],?_⟩
  change Real.exp _=Real.exp _/Real.exp _^2
  rw [←sq,←Real.exp_sub];congr 1;linarith

/-- The normalized principal metric is diagonal with the ordered transverse and axial entries. -/
theorem net_principal_diagonal (w : ℝ → ℝ → ℝ) (a b E : ℝ) (z : V) :
    principalMetric w a b E z=diagonal ![a^2/(w (z 0) (z 1)),b^2*w (z 0) (z 1),E^2] := by
  ext i j;fin_cases i <;> fin_cases j <;> rfl

/-- Area-normalized material and spatial Gram matrices of the two actual
developments at the original physical point, with their common affine quotient. -/
theorem physical_net_area_forms {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (four : netFourZero L F.base.coords) (an : AnalyticAt ℝ (L 1) F.base.coords) :
    ∃ (G : V → V) (a b c e : ℝ), G 0=f.chart.base.coords ∧ ContDiffAt ℝ 2 G 0 ∧ 0<b ∧ 0<e ∧
      let w:=fun x y=> (a*x+b)/(c*y+e)
      (pullMetric G =ᶠ[𝓝 0] principalMetric w 1 1 1) ∧
      (pullMetric (placed f.chart ∘ G) =ᶠ[𝓝 0] principalMetric w (Real.sqrt (d 1)) (Real.sqrt (d 2)) (Real.sqrt (d 0))) := by
  let o:=F.base.coords
  let l:=Real.exp (L 0 o)
  let k : V:=![Real.sqrt (d 0)/l,Real.sqrt (d 1),l*Real.sqrt (d 2)]
  let H:=netAreaParameters o k
  let G:=placed J ∘ H
  have H0 : H 0=o:=(net_area_parameters_data o k 0).2.1
  have sH : ContDiff ℝ ∞ H:=(Cartesian.linear (netAreaMatrix k)).contDiff.add contDiff_const
  have lim : Tendsto H (𝓝 0) (𝓝 o):=H0 ▸ sH.continuous.continuousAt.tendsto
  have js : o∈J.source:=by change F.base.coords∈_;rw [←net.2.1];exact J.hasBase
  have js0 : H 0∈J.source:=H0 ▸ js
  have mark : G 0=f.chart.base.coords:=by
    change placed J (H 0)=_;rw [H0,net.2.2.1,Function.comp_apply,net.1]
    exact congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have on : (placed f.chart ∘ G) =ᶠ[𝓝 (0:V)] placed F ∘ H := by
    have t : Tendsto (placed F) (𝓝 o) (𝓝 f.point):=net.1 ▸ (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt.tendsto
    filter_upwards [(t.comp lim).eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))] with z hz
    change placed f.chart (placed J (H z))=placed F (H z)
    rw [net.2.2.1,Function.comp_apply];exact congrArg Current.coords (f.chart.rightInv _ hz)
  obtain ⟨a,b,c,e,profile⟩:=fixed_net_planar_profile pos inj net four an
  let w:=fun x y : ℝ=>(a*k 1*x+(a*o 1+b))/(c*k 2*y+(c*o 2+e))
  refine ⟨G,a*k 1,a*o 1+b,c*k 2,c*o 2+e,mark,
    ((J.smooth.contDiffAt (J.openSource.mem_nhds js0)).comp _ sH.contDiffAt).of_le (by decide),
    profile.self_of_nhds.1,profile.self_of_nhds.2.1,?_⟩
  change (pullMetric G =ᶠ[𝓝 0] principalMetric w 1 1 1) ∧ _
  have both : ∀ᶠ z in 𝓝 (0:V),pullMetric G z=principalMetric w 1 1 1 z ∧
      pullMetric (placed f.chart ∘ G) z=principalMetric w (Real.sqrt (d 1)) (Real.sqrt (d 2)) (Real.sqrt (d 0)) z := by
    filter_upwards [lim.eventually profile,lim.eventually (fixed_net_squared_lengths net four),lim.eventually net.2.2.2,
      lim.eventually (F.openSource.mem_nhds F.hasBase),lim.eventually (J.openSource.mem_nhds js),on.eventually_nhds]
      with z pr ⟨v0,v1,v2⟩ data fz jz eq
    have prof : Real.exp (-2*L 1 (H z))=w (z 0) (z 1) :=by
      rw [pr.2.2];unfold w H
      rw [(net_area_parameters_data o k z).1];simp;ring_nf
    rw [prof] at v1 v2
    have sp:=net_area_gram (H:=placed F) o k L (fun _=>1) z ((F.smooth.contDiffAt (F.openSource.mem_nhds fz)).differentiableAt (by decide)) (fun S T=>(data.2.2.2 S T).1)
    have mt:=net_area_gram (H:=placed J) o k L (fun i=>(d i)⁻¹) z ((J.smooth.contDiffAt (J.openSource.mem_nhds jz)).differentiableAt (by decide)) (fun S T=>(data.2.2.2 S T).2)
    have gramEq : pullMetric (placed f.chart ∘ G) z=pullMetric (placed F ∘ H) z:=by
      have m : chartJac (placed f.chart ∘ G) z=chartJac (placed F ∘ H) z := by
        ext i j
        have ei : (fun v=>(placed f.chart ∘ G) v i) =ᶠ[𝓝 z] fun v=>(placed F ∘ H) v i:=eq.mono fun _ h=>congrFun h i
        exact DFunLike.congr_fun ei.fderiv_eq _
      simp only [pullMetric,m]
    have ln : l≠0:=Real.exp_ne_zero _
    change Real.exp (2*L 0 (H z))=l^2 at v0
    change Real.exp (2*L 2 (H z))=_/l^2 at v2
    rw [gramEq];unfold G H
    rw [mt,sp,net_principal_diagonal,net_principal_diagonal]
    have scale (i : Fin 3) :=Real.sq_sqrt (pos i).le
    have nz (i : Fin 3) :=(pos i).ne'
    change Real.exp (2*L 1 (H z))=(w (z 0) (z 1))⁻¹ at v1
    constructor <;> apply congrArg (fun v : V=>Matrix.diagonal v) <;> funext i <;> fin_cases i <;>
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        show netAreaParameters o k z=H z from rfl,v0,v1,v2] <;>
      simp [k,div_pow,mul_pow,scale,ln,nz] <;> field_simp [ln,nz] <;> ring_nf <;> simp [nz]
  exact ⟨both.mono fun _ h=>h.1,both.mono fun _ h=>h.2⟩
end
end Ericksen.OneTwist
