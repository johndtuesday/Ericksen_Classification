import Ericksen.PolarPressureRectangle

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- The radial and axial product cutoffs on the fixed rectangle. Only first derivatives,
unit mass and vanishing endpoint values are used. Signed cutoffs are also allowed. -/
structure PolarTubeTest (l h : ℝ) where
  w : ℝ→ℝ
  v : ℝ→ℝ
  dw : ℝ→ℝ
  dv : ℝ→ℝ
  radial : ∀ r,HasDerivAt w (dw r) r
  axial : ∀ z,HasDerivAt v (dv z) z
  cr : Continuous dw
  cz : Continuous dv
  wb : w 1=0 ∧ w 2=0
  vb : v l=0 ∧ v h=0
  wm : (∫ r in (1:ℝ)..2,w r)=1
  vm : (∫ z in l..h,v z)=1

/-- The three fixed weights in the signed identity: the pressure test, radial stress
weight after integration by parts, and axial stress weight without the factor b. -/
def polarTestWeights {l h : ℝ} (k : PolarTubeTest l h) (x : ℝ×ℝ) : Fin 3→ℝ :=
  ![k.w x.1*k.v x.2,(k.w x.1-x.1*k.dw x.1)*k.v x.2,x.1*k.w x.1*k.dv x.2]

/-- All three weights are continuous and admit a simultaneous positive bound on the
fixed test rectangle, independently of the angular interval or physical tube radius. -/
theorem polar_test_weight_bounds {l h : ℝ} (k : PolarTubeTest l h) :
    (∀ i,Continuous (fun x=>polarTestWeights k x i)) ∧
    ∃ W>0,∀ x∈Icc 1 2 ×ˢ Icc l h,∀ i,|polarTestWeights k x i|≤W := by
  have cw:=continuous_iff_continuousAt.mpr (fun r=>(k.radial r).continuousAt)
  have cv:=continuous_iff_continuousAt.mpr (fun z=>(k.axial z).continuousAt)
  have cdw:=k.cr
  have cdv:=k.cz
  have ct (i : Fin 3) : Continuous (fun x=>polarTestWeights k x i):=by
    fin_cases i <;> simp [polarTestWeights] <;> fun_prop (disch := first | exact cw | exact cv | exact k.cr | exact k.cz)
  obtain ⟨W,bnd⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s:=Icc 1 2 ×ˢ Icc l h) (f:=polarTestWeights k) (continuous_pi ct).continuousOn
  refine ⟨ct,max W 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro x hx i
  exact (norm_le_pi_norm (polarTestWeights k x) i).trans ((bnd x hx).trans (le_max_left ..))

/-- At a fixed angle, integration by parts shifts the radial and axial derivatives of the
actual stress components to the two cutoffs. In scaled coordinates r=u/b the residual is
(w-rw')v A - b r w v' H, where A=P_{uφ} and H=P_{zφ}. -/
theorem polar_cutoff_flux_identity {l h : ℝ} (ord : l≤h) (k : PolarTubeTest l h) (b : ℝ)
    (A H Ar Hz : ℝ×ℝ→ℝ)
    (ca : ContinuousOn A (Icc 1 2 ×ˢ Icc l h)) (ch : ContinuousOn H (Icc 1 2 ×ˢ Icc l h))
    (car : ContinuousOn Ar (Icc 1 2 ×ˢ Icc l h)) (chz : ContinuousOn Hz (Icc 1 2 ×ˢ Icc l h))
    (da : ∀ r∈Icc 1 2,∀ z∈Icc l h,HasDerivAt (fun s=>A (s,z)) (Ar (r,z)) r)
    (dh : ∀ r∈Icc 1 2,∀ z∈Icc l h,HasDerivAt (fun s=>H (r,s)) (Hz (r,z)) z) :
    polarBoxIntegral l h (fun x=>polarTestWeights k x 0*(x.1*Ar x+2*A x+b*x.1*Hz x))=
      polarBoxIntegral l h (fun x=>polarTestWeights k x 1*A x-b*polarTestWeights k x 2*H x) := by
  let D:=Icc (1:ℝ) 2 ×ˢ Icc l h
  let F (x : ℝ×ℝ):=x.1*k.w x.1*A x*k.v x.2
  let G (x : ℝ×ℝ):=b*x.1*k.w x.1*(k.v x.2*H x)
  let Fr (x : ℝ×ℝ):=((k.w x.1+x.1*k.dw x.1)*A x+x.1*k.w x.1*Ar x)*k.v x.2
  let Gz (x : ℝ×ℝ):=b*x.1*k.w x.1*(k.dv x.2*H x+k.v x.2*Hz x)
  let E (x : ℝ×ℝ):=polarTestWeights k x 1*A x-b*polarTestWeights k x 2*H x
  have cw:=continuous_iff_continuousAt.mpr (fun r=>(k.radial r).continuousAt)
  have cv:=continuous_iff_continuousAt.mpr (fun z=>(k.axial z).continuousAt)
  have r0 : ContinuousOn (fun x : ℝ×ℝ=>x.1) D:=continuous_fst.continuousOn
  have ww : ContinuousOn (fun x : ℝ×ℝ=>k.w x.1) D:=(cw.comp continuous_fst).continuousOn
  have vv : ContinuousOn (fun x : ℝ×ℝ=>k.v x.2) D:=(cv.comp continuous_snd).continuousOn
  have wd : ContinuousOn (fun x : ℝ×ℝ=>k.dw x.1) D:=(k.cr.comp continuous_fst).continuousOn
  have vd : ContinuousOn (fun x : ℝ×ℝ=>k.dv x.2) D:=(k.cz.comp continuous_snd).continuousOn
  have cFr : ContinuousOn Fr D:=(((ww.add (r0.mul wd)).mul ca).add ((r0.mul ww).mul car)).mul vv
  have cGz : ContinuousOn Gz D:=((continuousOn_const.mul r0).mul ww).mul ((vd.mul ch).add (vv.mul chz))
  have zf:=polar_box_zero_flux ord F G Fr Gz cFr cGz
    (fun r hr z hz=>by simpa [Fr,F] using (((hasDerivAt_id r).mul (k.radial r)).mul (da r hr z hz)).mul_const (k.v z))
    (fun r hr z hz=>by simpa [G,Gz] using ((k.axial z).mul (dh r hr z hz)).const_mul (b*r*k.w r))
    (fun z _=>by simp [F,k.wb.1,k.wb.2]) (fun r _=>by simp [G,k.vb.1,k.vb.2])
  have ce : ContinuousOn E D:=((polar_test_weight_bounds k).1 1).continuousOn.mul ca |>.sub
    ((continuousOn_const.mul ((polar_test_weight_bounds k).1 2).continuousOn).mul ch)
  calc
    _=polarBoxIntegral l h (fun x=>E x+(Fr x+Gz x)):=by
      congr 1;funext x;simp [E,Fr,Gz,polarTestWeights];ring
    _=polarBoxIntegral l h E+polarBoxIntegral l h (fun x=>Fr x+Gz x):=integral_add (polar_box_integrable ce) (polar_box_integrable (cFr.add cGz))
    _=_:=by rw [zf,add_zero]

end
end Ericksen.Plane.Dilation
