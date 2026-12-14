import Ericksen.PolarPressureCutoffs

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- Integrating a pressure derivative along the unwrapped angle commutes with testing
on the physical rectangle. The derivative needs continuity only on the closed prism. -/
theorem polar_sweep_increment {l h a e : ℝ} (ang : a≤e) (P D : ℝ×(ℝ×ℝ)→ℝ)
    (ct : ContinuousOn D (Icc a e ×ˢ (Icc 1 2 ×ˢ Icc l h)))
    (der : ∀ s∈Icc a e,∀ x∈Icc 1 2 ×ˢ Icc l h,HasDerivAt (fun t=>P (t,x)) (D (s,x)) s) :
    polarBoxIntegral l h (fun x=>P (e,x)-P (a,x))=(∫ t in a..e,polarBoxIntegral l h (fun x=>D (t,x))) := by
  let B:=Ioc (1:ℝ) 2 ×ˢ Ioc l h
  have sub : B⊆Icc 1 2 ×ˢ Icc l h:=Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ftc (x) (hx : x∈B) : (∫ t in a..e,D (t,x))=P (e,x)-P (a,x):=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht;exact der t (by simpa only [uIcc_of_le ang] using ht) x (sub hx)
    · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ang]
      exact ct.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht=>⟨ht,sub hx⟩)
  have int : Integrable D ((volume.restrict (Ioc a e)).prod ((volume.prod volume).restrict B)):=by
    rw [Measure.prod_restrict]
    exact (ct.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self sub)
  rw [polarBoxIntegral]
  calc
    _ = ∫ x in B, (∫ t in a..e,D (t,x)) ∂volume.prod volume:=by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      exact fun x hx=>(ftc x hx).symm
    _ = _:=by
      simp only [intervalIntegral.integral_of_le ang,polarBoxIntegral]
      exact (integral_integral_swap (f:=fun t x=>D (t,x)) int).symm

/-- Exact cylindrical data on one finite lifted angular prism, expressed in r=u/b and
physical axial height. The pressure law is for p minus the angular normal stress, so no
derivative of that stress is required for the subsequent signed estimate. -/
structure PolarPressurePrism (l h a T b : ℝ) where
  pressure : ℝ×(ℝ×ℝ)→ℝ
  angular : ℝ×(ℝ×ℝ)→ℝ
  radial : ℝ×(ℝ×ℝ)→ℝ
  axial : ℝ×(ℝ×ℝ)→ℝ
  dr : ℝ×(ℝ×ℝ)→ℝ
  dz : ℝ×(ℝ×ℝ)→ℝ
  cJ : ContinuousOn angular (Icc a (a+T) ×ˢ (Icc 1 2 ×ˢ Icc l h))
  cA : ContinuousOn radial (Icc a (a+T) ×ˢ (Icc 1 2 ×ˢ Icc l h))
  cH : ContinuousOn axial (Icc a (a+T) ×ˢ (Icc 1 2 ×ˢ Icc l h))
  cAr : ContinuousOn dr (Icc a (a+T) ×ˢ (Icc 1 2 ×ˢ Icc l h))
  cHz : ContinuousOn dz (Icc a (a+T) ×ˢ (Icc 1 2 ×ˢ Icc l h))
  radialDeriv : ∀ t∈Icc a (a+T),∀ r∈Icc 1 2,∀ z∈Icc l h,
    HasDerivAt (fun s=>radial (t,s,z)) (dr (t,r,z)) r
  axialDeriv : ∀ t∈Icc a (a+T),∀ r∈Icc 1 2,∀ z∈Icc l h,
    HasDerivAt (fun s=>axial (t,r,s)) (dz (t,r,z)) z
  angularDeriv : ∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
    HasDerivAt (fun s=>pressure (s,x)-angular (s,x))
      (x.1*dr (t,x)+2*radial (t,x)+b*x.1*dz (t,x)) t

/-- Exact signed pressure identity on a finite lifted prism. It retains the angular stress
endpoint jump and moves both spatial derivatives onto the cutoffs. No periodicity or
pointwise pressure bounds enter the identity. -/
theorem polar_pressure_weak_identity {l h a T b : ℝ} (ord : l≤h) (time : 0<T)
    (k : PolarTubeTest l h) (p : PolarPressurePrism l h a T b) :
    polarBoxIntegral l h (fun x=>polarTestWeights k x 0*(p.pressure (a+T,x)-p.pressure (a,x)))=
      polarBoxIntegral l h (fun x=>polarTestWeights k x 0*(p.angular (a+T,x)-p.angular (a,x)))+
        ∫ t in a..a+T,polarBoxIntegral l h (fun x=>polarTestWeights k x 1*p.radial (t,x)-b*polarTestWeights k x 2*p.axial (t,x)) := by
  let B:=Icc (1:ℝ) 2 ×ˢ Icc l h
  let I:=Icc a (a+T)
  let K:=polarTestWeights k
  let D (y : ℝ×(ℝ×ℝ)):=K y.2 0*(y.2.1*p.dr y+2*p.radial y+b*y.2.1*p.dz y)
  let P (y : ℝ×(ℝ×ℝ)):=K y.2 0*(p.pressure y-p.angular y)
  have ang : a≤a+T:=by linarith
  have cr : ContinuousOn (fun y : ℝ×(ℝ×ℝ)=>y.2.1) (I ×ˢ B):=(continuous_fst.comp continuous_snd).continuousOn
  have cD : ContinuousOn D (I ×ˢ B):=(((polar_test_weight_bounds k).1 0).comp continuous_snd).continuousOn.mul
    (((cr.mul p.cAr).add (continuousOn_const.mul p.cA)).add ((continuousOn_const.mul cr).mul p.cHz))
  have iden:=polar_sweep_increment ang P D cD (fun t ht x hx=>(p.angularDeriv t ht x hx).const_mul (K x 0))
  have restrict {f : ℝ×(ℝ×ℝ)→ℝ} (c : ContinuousOn f (I ×ˢ B)) {t : ℝ} (ht : t∈I) :
      ContinuousOn (fun x=>f (t,x)) B:=c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx=>⟨ht,hx⟩)
  have changeOrder : (∫ t in a..a+T,polarBoxIntegral l h (fun x=>D (t,x)))= _ :=
    intervalIntegral.integral_congr (g:=fun t=>polarBoxIntegral l h (fun x=>K x 1*p.radial (t,x)-b*K x 2*p.axial (t,x))) (by
      intro t ht
      have mem : t∈I:=by simpa only [uIcc_of_le ang] using ht
      exact polar_cutoff_flux_identity ord k b _ _ _ _ (restrict p.cA mem) (restrict p.cH mem)
        (restrict p.cAr mem) (restrict p.cHz mem) (p.radialDeriv t mem) (p.axialDeriv t mem))
  rw [←changeOrder,←iden]
  let J (x : ℝ×ℝ):=K x 0*(p.angular (a+T,x)-p.angular (a,x))
  have cJ : ContinuousOn J B:=((polar_test_weight_bounds k).1 0).continuousOn.mul
    ((restrict p.cJ (right_mem_Icc.mpr ang)).sub (restrict p.cJ (left_mem_Icc.mpr ang)))
  have intDiff : IntegrableOn (fun x=>P (a+T,x)-P (a,x)) (Ioc 1 2 ×ˢ Ioc l h) (volume.prod volume):=by
    have continuousDiff : ContinuousOn (fun x=>∫ t in a..a+T,D (t,x)) B:=by
      let clip : ℝ×ℝ→ℝ×ℝ:=fun x=>(max 1 (min 2 x.1),max l (min h x.2))
      let extend (x : ℝ×ℝ) (t : ℝ):=D (max a (min (a+T) t),clip x)
      have tmem (t : ℝ) : max a (min (a+T) t)∈I:=⟨le_max_left ..,max_le ang (min_le_left ..)⟩
      have xmem (x : ℝ×ℝ) : clip x∈B:=⟨⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩,⟨le_max_left ..,max_le ord (min_le_left ..)⟩⟩
      have ct : Continuous (Function.uncurry extend):=by
        apply cD.comp_continuous (f:=fun y : (ℝ×ℝ)×ℝ=>(max a (min (a+T) y.2),clip y.1)) (by dsimp [clip];fun_prop)
        exact fun y=>⟨tmem _,xmem _⟩
      apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) ct a (a+T)).continuousOn.congr
      intro x hx;apply intervalIntegral.integral_congr
      intro t ht;rw [uIcc_of_le ang] at ht
      simp [extend,clip,min_eq_right hx.1.2,max_eq_right hx.1.1,min_eq_right hx.2.2,max_eq_right hx.2.1,min_eq_right ht.2,max_eq_right ht.1]
    apply polar_box_integrable
    apply continuousDiff.congr
    intro x hx;symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>P (t,x))
    · intro t ht;exact (p.angularDeriv t (by simpa only [uIcc_of_le ang] using ht) x hx).const_mul (K x 0)
    · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ang]
      exact cD.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht=>⟨ht,hx⟩)
  change _=polarBoxIntegral l h J+polarBoxIntegral l h _
  calc
    _ = polarBoxIntegral l h (fun x=>J x+(P (a+T,x)-P (a,x))):=by congr 1;funext x;dsimp [J,P,K];ring
    _ = _:=integral_add (polar_box_integrable cJ) intDiff

end
end Ericksen.Plane.Dilation
