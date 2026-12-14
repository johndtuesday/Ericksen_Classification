import Ericksen.PolarTubeProjector

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- Signed unweighted rectangular integral in scaled radius r=u/b and physical axial
height z. Cutoff factors are supplied in the integrand. -/
def polarBoxIntegral (l h : ℝ) (F : ℝ×ℝ→ℝ) : ℝ :=
  ∫ x in Ioc (1:ℝ) 2 ×ˢ Ioc l h,F x ∂volume.prod volume

/-- Continuous data on the closed test rectangle are integrable on its half-open interior
with the same endpoints. No hypotheses away from the rectangle are needed. -/
theorem polar_box_integrable {l h : ℝ} {F : ℝ×ℝ→ℝ}
    (ct : ContinuousOn F (Icc 1 2 ×ˢ Icc l h)) :
    IntegrableOn F (Ioc 1 2 ×ˢ Ioc l h) (volume.prod volume) :=
  (ct.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Evaluate the rectangular integral by axial slices or, after Fubini, by radial slices. -/
theorem polar_box_slices {l h : ℝ} (ord : l≤h) {F : ℝ×ℝ→ℝ}
    (ct : ContinuousOn F (Icc 1 2 ×ˢ Icc l h)) :
    polarBoxIntegral l h F=(∫ r in (1:ℝ)..2,∫ z in l..h,F (r,z)) ∧
    polarBoxIntegral l h F=(∫ z in l..h,∫ r in (1:ℝ)..2,F (r,z)) := by
  have hr : (1:ℝ)≤2:=by norm_num
  have int:=polar_box_integrable ct
  simp only [polarBoxIntegral,intervalIntegral.integral_of_le ord,intervalIntegral.integral_of_le hr]
  have first:=setIntegral_prod F int
  refine ⟨first,first.trans ?_⟩
  apply integral_integral_swap
  rwa [Measure.prod_restrict]

/-- An absolute bound on a continuous integrand gives its rectangular integral bound
with the exact axial length; the normalized radial interval has length one. -/
theorem polar_box_bound {l h E : ℝ} (ord : l≤h) {F : ℝ×ℝ→ℝ}
    (ct : ContinuousOn F (Icc 1 2 ×ˢ Icc l h))
    (bound : ∀ x∈Icc 1 2 ×ˢ Icc l h,|F x|≤E) :
    |polarBoxIntegral l h F|≤E*(h-l) := by
  rw [(polar_box_slices ord ct).1]
  have inner (r : ℝ) (hr : r∈Icc (1:ℝ) 2) :
      ‖∫ z in l..h,F (r,z)‖≤E*(h-l):=by
    rw [←abs_of_nonneg (sub_nonneg.mpr ord)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    rw [uIoc_of_le ord] at hz
    exact bound _ ⟨hr,Ioc_subset_Icc_self hz⟩
  have hb:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=2)
    (fun r hr=>inner r (Ioc_subset_Icc_self (by simpa only [uIoc_of_le (by norm_num : (1:ℝ)≤2)] using hr)))
  norm_num [Real.norm_eq_abs] at hb;exact hb

/-- A normalized product test reads a constant exactly, including its sign. -/
theorem polar_box_constant {l h c : ℝ} (ord : l≤h) (w v : ℝ→ℝ)
    (wm : (∫ r in (1:ℝ)..2,w r)=1) (vm : (∫ z in l..h,v z)=1) :
    polarBoxIntegral l h (fun x=>c*(w x.1*v x.2))=c := by
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)] at wm
  rw [intervalIntegral.integral_of_le ord] at vm
  rw [polarBoxIntegral,integral_const_mul,setIntegral_prod_mul,wm,vm];ring

/-- Integration on a compact rectangle annihilates the derivative of a radial flux with
zero radial boundary values plus the derivative of an axial flux with zero axial boundary
values. Each boundary cancellation uses the fundamental theorem on actual slices. -/
theorem polar_box_zero_flux {l h : ℝ} (ord : l≤h) (F G Fr Gz : ℝ×ℝ→ℝ)
    (cr : ContinuousOn Fr (Icc 1 2 ×ˢ Icc l h)) (cz : ContinuousOn Gz (Icc 1 2 ×ˢ Icc l h))
    (dr : ∀ r∈Icc 1 2,∀ z∈Icc l h,HasDerivAt (fun s=>F (s,z)) (Fr (r,z)) r)
    (dz : ∀ r∈Icc 1 2,∀ z∈Icc l h,HasDerivAt (fun s=>G (r,s)) (Gz (r,z)) z)
    (br : ∀ z∈Icc l h,F (2,z)=F (1,z)) (bz : ∀ r∈Icc 1 2,G (r,h)=G (r,l)) :
    polarBoxIntegral l h (fun x=>Fr x+Gz x)=0 := by
  have hr : (1:ℝ)≤2:=by norm_num
  have rad (z : ℝ) (hz : z∈Icc l h) : (∫ r in (1:ℝ)..2,Fr (r,z))=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r=>F (r,z)) _ _,br z hz,sub_self]
    · intro r hyp;exact dr r (by simpa only [uIcc_of_le hr] using hyp) z hz
    · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hr]
      exact cr.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy=>⟨hy,hz⟩)
  have ax (r : ℝ) (hr' : r∈Icc 1 2) : (∫ z in l..h,Gz (r,z))=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun z=>G (r,z)) _ _,bz r hr',sub_self]
    · intro z hyp;exact dz r hr' z (by simpa only [uIcc_of_le ord] using hyp)
    · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ord]
      exact cz.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy=>⟨hr',hy⟩)
  have first : polarBoxIntegral l h Fr=0:=by
    rw [(polar_box_slices ord cr).2]
    simpa using intervalIntegral.integral_congr (g:=fun _=>0) (fun z hz=>rad z (by simpa only [uIcc_of_le ord] using hz))
  have second : polarBoxIntegral l h Gz=0:=by
    rw [(polar_box_slices ord cz).1]
    simpa using intervalIntegral.integral_congr (g:=fun _=>0) (fun r hr'=>ax r (by simpa only [uIcc_of_le hr] using hr'))
  exact (integral_add (polar_box_integrable cr) (polar_box_integrable cz)).trans (by change polarBoxIntegral l h Fr+polarBoxIntegral l h Gz=0;rw [first,second,add_zero])

end
end Ericksen.Plane.Dilation
