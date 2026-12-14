import Ericksen.NetPhysicalAreaForms
import Ericksen.NetAffineAlternative
import Ericksen.PhysicalTwoTwistExclusion
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
noncomputable section

/-- The two exact listed families for constant simple spectrum, including the
original-chart neighborhood, rigid motions, regular parameters, and volume constraint. -/
def netListedAlternatives (c : Chart) : Prop :=
  (∃ (M : Mat) (v : V) (hm : M.det=1),listedFamily c (.affine M v hm)) ∨
  ∃ (A M K E R : ℝ) (hA : 0<A) (hR : 0<R) (vol : A^2*M*E=1),listedFamily c (.logCylinder A M K E R hA hR vol)

/-- An affine quotient with positive numerator and denominator at the center
satisfies both one-variable flatness laws on an open rectangle, including zero slopes. -/
theorem net_quotient_rectangle (a b c e : ℝ) (hb : 0<b) (he : 0<e) :
    let w:=fun x y : ℝ=>(a*x+b)/(c*y+e)
    ∃ I J : Set ℝ,IsOpen I ∧ IsOpen J ∧ Convex ℝ I ∧ Convex ℝ J ∧ 0∈I ∧ 0∈J ∧
    (∀ x∈I,∀ y∈J,0<w x y) ∧
    (∀ y∈J,∀ x∈I,let g:=fun t=>w t y
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧ deriv (deriv g) x=0) ∧
    (∀ x∈I,∀ y∈J,let g:=fun t=>(w x t)⁻¹
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y ∧ deriv (deriv g) y=0) := by
  intro w
  have interval (p q : ℝ) (hq : 0<q) : ∃ r>0,∀ s∈Metric.ball (0:ℝ) r,0<p*s+q := by
    apply Metric.mem_nhds_iff.mp
    apply (continuous_const.mul continuous_id |>.add continuous_const).continuousAt.tendsto.eventually
    apply lt_mem_nhds;simpa using hq
  obtain ⟨r,rp,I⟩:=interval a b hb
  obtain ⟨s,sp,J⟩:=interval c e he
  refine ⟨_,_,Metric.isOpen_ball,Metric.isOpen_ball,convex_ball _ _,convex_ball _ _,Metric.mem_ball_self rp,
    Metric.mem_ball_self sp,fun x hx y hy=>div_pos (I _ hx) (J _ hy),?_,?_⟩
  · intro y _ x _
    have jet (t : ℝ) : HasDerivAt (fun z=>w z y) (a/(c*y+e)) t:=by
      simpa [w] using ((((hasDerivAt_id t).const_mul a).add_const b).div_const (c*y+e))
    have eq : deriv (fun z=>w z y)=fun _=>a/(c*y+e):=funext fun t=>(jet t).deriv
    dsimp only;rw [eq];exact ⟨(jet x).differentiableAt,differentiableAt_const _,deriv_const _ _⟩
  · intro x _ y _
    have jet (t : ℝ) : HasDerivAt (fun z=>(w x z)⁻¹) (c/(a*x+b)) t:=by
      simpa [w,inv_div] using ((((hasDerivAt_id t).const_mul c).add_const e).div_const (a*x+b))
    have eq : deriv (fun z=>(w x z)⁻¹)=fun _=>c/(a*x+b):=funext fun t=>(jet t).deriv
    dsimp only;rw [eq];exact ⟨(jet y).differentiableAt,differentiableAt_const _,deriv_const _ _⟩

/-- Actual four-zero coordinates yield an exact affine or logarithmic-cylinder
family witness on the physical placement. -/
theorem physical_four_zero_listed {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (four : netFourZero L F.base.coords) (an : AnalyticAt ℝ (L 1) F.base.coords) : netListedAlternatives f.chart := by
  by_cases aff : ∃ (A : V →L[ℝ] V) (b : V),placed f.chart =ᶠ[𝓝 f.chart.base.coords] fun x=>A x+b
  · obtain ⟨_,_,eq⟩:=aff;exact Or.inl (net_affine_listed f.inc.1 eq)
  obtain ⟨G,a,b,c,e,mark,reg,hb,he,src,dst⟩:=physical_net_area_forms pos inj net four an
  obtain ⟨I,J',oi,oj,ci,cj,xi,yj,wp,xx,yy⟩:=net_quotient_rectangle a b c e hb he
  have vol : Real.sqrt (d 1)*Real.sqrt (d 2)*Real.sqrt (d 0)=1 := by
    rw [←Real.sqrt_mul (pos 1).le,←Real.sqrt_mul (mul_pos (pos 1) (pos 2)).le,
      show d 1*d 2*d 0=d 0*d 1*d 2 by ring,physical_net_spectrum_volume f,Real.sqrt_one]
  apply Or.inr
  exact listed_of_principal_rectangle _ _ _ mark reg (fun A b eq=>aff ⟨A,b,eq⟩) _ _ _ _
    (Real.sqrt_pos.mpr (pos 1)) (Real.sqrt_pos.mpr (pos 2)) vol src dst oi oj ci cj xi yj wp xx yy

/-- The physical zero-twist branch returns its two listed alternatives from
the original marked chart, with no normalized net or fixed axis supplied. -/
theorem physical_zero_twist_listed {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (zero : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0) : netListedAlternatives f.chart := by
  obtain ⟨F,J,L,net⟩:=physical_normalized_net f pos inj zero
  obtain ⟨σ,four⟩:=physical_net_four_zero_label pos inj lo hi net
  have ord:=net_ratio_positive_of_order (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  exact physical_four_zero_listed (f:=netLabelFrame σ f) (fun i=>pos (σ i)) (inj.comp σ.injective) (physical_net_relabel net σ) four
    (net_label_lengths_analytic σ (physical_net_chart_analytic pos inj net ord).self_of_nhds.1 _)

/-- The full constant-simple-spectrum geometric return on a physical frame:
under the dimension bound at that spectrum the only placements are affine and F5. -/
theorem simple_spectrum_geometric_return {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (bound : DimensionBound d) :
    netListedAlternatives f.chart :=
  physical_zero_twist_listed f pos inj lo hi (physical_all_twists_zero f pos inj bound)

/-- Pointwise spectral diagonalization near the mark suffices for the geometric
return. A smooth oriented eigenframe is constructed from the actual placement. -/
theorem simple_chart_geometric_return (c : Chart) (inc : incompressible c) {d : V} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (bound : DimensionBound d)
    (spec : ∀ᶠ y in 𝓝 (c.place c.base).coords,∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal d)) : netListedAlternatives c := by
  obtain ⟨f,eq⟩:=basedFrame_of_chart c inc d inj spec
  exact eq ▸ simple_spectrum_geometric_return f pos inj lo hi bound
end
end Ericksen.OneTwist
