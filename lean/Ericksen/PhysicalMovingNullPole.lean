import Ericksen.MovingNullCoordinates
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The fully coupled physical orthogonal net at positive signed speeds
has one analytic developing chart across a family of middle-pole leaves,
for a common Killing field or a rate-one proper homothety. -/
theorem physical_moving_null_pole {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    movingMiddlePoleChart L (fun i=>d i-d 1) F.base.coords := by
  have ord := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have null := physical_similarity_null_neighborhood rate pos inj lo hi net law initial coupled
  apply moving_middle_null_chart (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
    (fun i ne=>sub_ne_zero.mpr (inj.ne ne)) _ (null.mono fun _ h=>h.1) null.self_of_nhds.2.1
  filter_upwards [physical_net_pole_zero pos inj net] with y eq
  have gap : (fun i=> -(1:ℝ)*d 1+1*d i)=(fun i=>d i-d 1) := by funext i;ring
  have a := eq 1 0 2 (by decide) (by decide) (by decide) 1 one_ne_zero
  have b := eq 1 2 0 (by decide) (by decide) (by decide) 1 one_ne_zero
  rw [gap] at a b
  intro i j;fin_cases i <;> fin_cases j
  exact a.2.2.1
  exact a.2.2.2
  exact b.2.2.2
  exact b.2.2.1

end
end Ericksen.OneTwist
