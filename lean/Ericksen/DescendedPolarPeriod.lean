import Ericksen.SignedPolarPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- A descending Cartesian differential of a lifted pressure gives one constant increment
on the entire connected angular tube. Translation in the unwrapped angle has identity derivative. -/
theorem polar_increment_of_descended_differential (p : ℝ×(ℝ×ℝ)→ℝ) (T : ℝ)
    (U : Set (ℝ×(ℝ×ℝ))) (op : IsOpen U) (conn : IsPreconnected U)
    (shift : ∀ x∈U,x+(T,0,0)∈U) (dp : DifferentiableOn ℝ p U)
    (desc : ∀ x∈U,fderiv ℝ p (x+(T,0,0))=fderiv ℝ p x) :
    ∃ c : ℝ,∀ x∈U,p (x+(T,0,0))-p x=c := by
  let f (x : ℝ×(ℝ×ℝ)):=p (x+(T,0,0))
  have df (x) (hx : x∈U) : HasFDerivAt f (fderiv ℝ p x) x:=by
    have d:=(dp.differentiableAt (op.mem_nhds (shift x hx))).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (T,0,0))
    simpa only [f,ContinuousLinearMap.comp_id,desc x hx] using d
  obtain ⟨c,eq⟩:=op.exists_eq_add_of_fderiv_eq conn (fun x hx=>(df x hx).differentiableAt.differentiableWithinAt) dp
    (fun x hx=>(df x hx).fderiv)
  exact ⟨c,fun x hx=>by have hh : p (x+(T,0,0))=p x+c:=eq hx;linarith⟩

/-- A constant endpoint increment on one pressure prism is read exactly by its signed
average after multiplication by the angular length. -/
theorem polar_mean_of_constant_increment {l h a T b c : ℝ} (ord : l≤h)
    (k : PolarTubeTest l h) (p : PolarPressurePrism l h a T b)
    (fixed : ∀ x∈Icc 1 2 ×ˢ Icc l h,p.pressure (a+T,x)-p.pressure (a,x)=c) :
    polarPressureMean k p=c/T := by
  unfold polarPressureMean
  congr 1
  refine Eq.trans ?_ (polar_box_constant (c:=c) ord k.w k.v k.wm k.vm)
  apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro x hx
  dsimp only
  rw [fixed x (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hx)]
  change k.w x.1*k.v x.2*c=c*(k.w x.1*k.v x.2)
  ring

/-- On shrinking annuli a single constant pressure increment with the projector rates
must vanish. Existence of the actual local pressure data is enough at each small positive
scale; the derivatives of the stresses need no uniform bound. -/
theorem shrinking_polar_pressure_period {l h a T α M c : ℝ} (ord : l≤h) (time : 0<T)
    (pa : 0<α) (pM : 0<M) (k : PolarTubeTest l h)
    (data : ∀ᶠ b : ℝ in 𝓝[>] 0,∃ p : PolarPressurePrism l h a T b,
      (∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
        |p.angular (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.radial (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.axial (t,x)|≤M*(b*x.1)^α) ∧
      ∀ x∈Icc 1 2 ×ˢ Icc l h,p.pressure (a+T,x)-p.pressure (a,x)=c) : c=0 := by
  obtain ⟨C,_,rate⟩:=signed_polar_pressure_rate ord pa pM k
  have p2 : 0<2*α:=by positivity
  have p1 : 0<1+α:=by positivity
  let E (b : ℝ):=C*((1+T⁻¹)*b^(2*α)+b^(1+α))
  have ct : Continuous E:=continuous_const.mul ((continuous_const.mul (Real.continuous_rpow_const p2.le)).add (Real.continuous_rpow_const p1.le))
  have lim : Tendsto E (𝓝[>] 0) (𝓝 0):=by
    have z : E 0=0:=by simp [E,Real.zero_rpow p2.ne',Real.zero_rpow p1.ne']
    simpa only [z] using (show Tendsto E (𝓝[>] (0:ℝ)) (𝓝 (E 0)) from ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have small : ∀ᶠ b : ℝ in 𝓝[>] 0,|c/T|≤E b:=by
    filter_upwards [data,self_mem_nhdsWithin] with b hb pb
    obtain ⟨p,est,fixed⟩:=hb
    simpa only [polar_mean_of_constant_increment ord k p fixed] using rate a T b p time pb est
  exact (div_eq_zero_iff.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds lim small))).resolve_right time.ne'

end
end Ericksen.Plane.Dilation
