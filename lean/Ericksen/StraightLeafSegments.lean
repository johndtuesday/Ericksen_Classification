import Ericksen.RulingTransportUniqueness
import Ericksen.RankOnePrincipalFrame
namespace Ericksen.Repeated
open Set Metric Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- An ambient C¹ field with zero derivative along itself is constant along
the actual affine lines in its initial direction. The signed-time conclusion
holds on one product neighborhood of the mark. -/
theorem ruling_straight_segments {D : V→V} {x : V} (sd : ContDiffAt ℝ 1 D x)
    (acc : ∀ᶠ y in 𝓝 x,fderiv ℝ D y (D y)=0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),D (z.2+z.1 • D z.2)=D z.2 := by
  let X (z : ℝ×V):=z.2+z.1 • D z.2
  have xb : X (0,x)=x:=by simp [X]
  have cont : ContinuousAt X (0,x) := continuousAt_snd.add (continuousAt_fst.smul (sd.continuousAt.comp continuousAt_snd))
  have lim : Tendsto X (𝓝 (0,x)) (𝓝 x):=by simpa only [xb] using cont.tendsto
  let C:=‖fderiv ℝ D x‖+1
  have bound : ∀ᶠ y in 𝓝 x,‖fderiv ℝ D y‖<C :=
    (sd.fderiv_right (m:=0) (by decide)).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  let H (t : ℝ) (y : V):=D (X (t,y))-D y
  have h:=ruling_transport_zero (H:=H) (x:=x) (C:=C) (Eventually.of_forall fun y=>by simp [H,X])
  apply (h ?_).mono fun _ a=>sub_eq_zero.mp a
  filter_upwards [lim.eventually (sd.eventually (by decide)),lim.eventually acc,lim.eventually bound] with z s a b
  have path : HasDerivAt (fun t=>X (t,z.2)) (D z.2) z.1 := by simpa [X] using ((hasDerivAt_id z.1).smul_const (D z.2)).const_add z.2
  refine ⟨fderiv ℝ D (X z) (D z.2),((s.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt z.1 path).sub_const _,?_⟩
  have eq : fderiv ℝ D (X z) (H z.1 z.2)= -fderiv ℝ D (X z) (D z.2) := by change fderiv ℝ D (X z) (D (X z)-D z.2)=_;rw [map_sub,a,zero_sub]
  rw [←norm_neg,←eq]
  exact ((fderiv ℝ D (X z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right b.le (norm_nonneg _))

/-- Any differentiable first integral is constant on the same geometric
straight segments. This applies to the vector normal and the scalar leaf label. -/
theorem ruling_segment_first_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : V→V} {F : V→E} {x : V} (sd : ContDiffAt ℝ 1 D x)
    (acc : ∀ᶠ y in 𝓝 x,fderiv ℝ D y (D y)=0)
    (invariant : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D y)=0) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),F (z.2+z.1 • D z.2)=F z.2 := by
  let X (z : ℝ×V):=z.2+z.1 • D z.2
  have cont : ContinuousAt X (0,x):=continuousAt_snd.add (continuousAt_fst.smul (sd.continuousAt.comp continuousAt_snd))
  have lim : Tendsto X (𝓝 (0,x)) (𝓝 x) := by simpa [X] using cont.tendsto
  have h:=ruling_transport_constant (H:=fun t y=>F (X (t,y))) (x:=x)
  suffices d : ∀ᶠ z in 𝓝 ((0:ℝ),x),HasDerivAt (fun t=>F (X (t,z.2))) 0 z.1 by simpa [X] using h d
  filter_upwards [ruling_straight_segments sd acc,lim.eventually invariant] with z e d
  have path : HasDerivAt (fun t=>X (t,z.2)) (D z.2) z.1 := by simpa [X] using ((hasDerivAt_id z.1).smul_const (D z.2)).const_add z.2
  have vel := d.1.hasFDerivAt.comp_hasDerivAt z.1 path
  rw [←show D (X z)=D z.2 from e,d.2] at vel
  exact vel

end
end Ericksen.Repeated
