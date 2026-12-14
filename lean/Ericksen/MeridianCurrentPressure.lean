import Ericksen.SphericalRotationCurrent
import Ericksen.CylindricalArcRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

/-- The squared transverse radius of the spherical placement and its
radial and longitude derivatives read directly from the two motion laws. -/
theorem spherical_transverse_derivatives {P : V → V} {q : V} {k η : ℝ}
    (dp : DifferentiableAt ℝ P q)
    (rad : q 0 • fderiv ℝ P q (basisVector 0)=P q+η • (axisRotation k).field (P q))
    (rot : fderiv ℝ P q (basisVector 1)=(axisRotation k).field (P q)) :
    let H := fun x => (P x 0)^2+(P x 1)^2
    q 0*partialD 0 H q=2*H q ∧ partialD 1 H q=0 := by
  intro H
  have a (i : Fin 3) := hasFDerivAt_pi'.mp dp.hasFDerivAt i
  have d := ((a 0).mul (a 0)).add ((a 1).mul (a 1))
  have row (i : Fin 3) : partialD i H q=2*P q 0*fderiv ℝ P q (basisVector i) 0+2*P q 1*fderiv ℝ P q (basisVector i) 1 := by
    unfold partialD; rw [show fderiv ℝ H q=_ from (by simpa only [H,pow_two] using d.fderiv)]; simp [ContinuousLinearMap.comp_apply]; ring
  rw [axis_rotation_field] at rad rot
  rw [row,row,rot]
  have r0 := congrFun rad 0
  have r1 := congrFun rad 1
  simp [Pi.smul_apply] at r0 r1
  constructor
  · dsimp only [H]; linear_combination 2*P q 0*r0+2*P q 1*r1
  · simp; ring

private theorem section_value (u : ℝ) : angularSphere (angularSection u)=cartesianMeridian u := by
  ext i; fin_cases i <;> simp [angularSphere,angularSection,cartesianMeridian,unitMeridian,meridianEmbedding,cyl]

private theorem section_deriv (t : ℝ) : HasDerivAt angularSection (basisVector 2) t := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i
  exact hasDerivAt_const t 1
  exact hasDerivAt_const t 0
  exact hasDerivAt_id' t

/-- The angular current on the physical unit meridian has slope given
by the measured angular pressure minus three times the Euler drift
contribution. All data and derivatives are taken on the original germ. -/
theorem physical_angular_current_pressure {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u)) :
    let f := placed m.frame.chart
    let X := f ∘ cartesianMeridian
    let L := forceSlope f (axisRotation 1) m.frame.chart.base.coords
    ∀ᶠ t in 𝓝 u,HasDerivAt (arcCurrent X) (L/k-3*m.drift*k*arcRadiusSq X t) t := by
  intro f X L
  let o := angularSection u
  let P := f ∘ angularSphere
  let H := fun q => (P q 0)^2+(P q 1)^2
  let g := axisRotation 1
  let flux := killingFlux (pullMetric f) g
  let B := piolaFlux angularSphere flux
  let η := m.drift
  let K := fun q => (axisRotation k).field (P q)
  let b0 := fun q : V => q 0*η*k^2*H q
  let b1 := fun q : V => (1-(q 2)^2)⁻¹*(k^2*H q)
  have mark : angularSphere o=m.frame.chart.base.coords := (section_value u).trans m.mark.symm
  have lim : Tendsto angularSphere (𝓝 o) (𝓝 m.frame.chart.base.coords) := mark ▸ (angular_sphere_smooth hu).continuousAt.tendsto
  have base := m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase
  have reg {x : V} (mem : x∈m.frame.chart.source) : ContDiffAt ℝ 2 f x :=
    (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds mem)).of_le (by decide)
  obtain ⟨_,_,bal,_⟩ := metric_pressures_of_incompressible m.frame.chart m.frame.inc
  have fd : ∀ᶠ x in 𝓝 m.frame.chart.base.coords,DifferentiableAt ℝ f x :=
    Filter.Eventually.mono base fun x hx => (reg hx).differentiableAt (by norm_num)
  have slope := forceSlope_germ g (axisRotation k) f (reg m.frame.chart.hasBase) (fd.and m.rotation) bal
  have data : ∀ᶠ q in 𝓝 o,
      ContDiffAt ℝ 2 P q ∧ 0<q 0 ∧ q 2∈Ioo (-1:ℝ) 1 ∧
      B q 0=b0 q ∧ B q 1=b1 q ∧ B q 2=(1-(q 2)^2)*dot (fderiv ℝ P q (basisVector 2)) (K q) ∧
      q 0*partialD 0 H q=2*H q ∧ partialD 1 H q=0 ∧ vectorDiv B q=(q 0)^2*L := by
    filter_upwards [lim.eventually base,lim.eventually m.rotation,lim.eventually m.dilation,lim.eventually slope,
      (continuousAt_apply (x:=o) (i:=2)).eventually (isOpen_Ioo.mem_nhds hu),
      (continuousAt_apply (x:=o) (i:=0)).eventually (lt_mem_nhds (show 0<o 0 from one_pos))] with q mem rot dil sl ht hr
    have df := (reg mem).differentiableAt (by norm_num)
    have cp := (reg mem).comp q (angular_sphere_smooth ht)
    have dp := cp.differentiableAt (by norm_num)
    obtain ⟨rad,ang⟩ := spherical_physical_columns ht df rot dil
    obtain ⟨h0,h1⟩ := spherical_transverse_derivatives dp rad ang
    have eq := spherical_rotation_flux_at hr ht df rot
    have kk : dot (K q) (K q)=k^2*H q := by simp [K,H,axis_rotation_field,dot,Fin.sum_univ_three]; ring
    have pk : dot (P q+η • K q) (K q)=η*(k^2*H q) := by simp [K,H,axis_rotation_field,dot,Fin.sum_univ_three]; ring
    have radial : q 0*dot (fderiv ℝ P q (basisVector 0)) (K q)=η*(k^2*H q) := by
      change q 0*dotProduct _ _=_
      rw [←smul_eq_mul,←smul_dotProduct,rad]; exact pk
    refine ⟨cp,hr,ht,?_,?_,eq 2,h0,h1,?_⟩
    · change piolaFlux angularSphere flux q 0=_
      rw [eq 0]; change (q 0)^2*dot (fderiv ℝ P q (basisVector 0)) (K q)=q 0*η*k^2*H q
      linear_combination q 0*radial
    · rw [show B q 1=_ from eq 1]
      change (1-(q 2)^2)⁻¹*dot (fderiv ℝ P q (basisVector 1)) (K q)=_
      rw [ang,kk]
    · have entries := pullMetric_diff f (reg mem)
      have dg : DifferentiableAt ℝ g.field (angularSphere q) := by
        have a : HasFDerivAt g.field g.rotation (angularSphere q) := by simpa [Generator.field] using g.rotation.hasFDerivAt.add_const g.translation
        exact a.differentiableAt
      have dw : DifferentiableAt ℝ flux (angularSphere q) := by
        apply differentiableAt_pi.mpr; intro i
        change DifferentiableAt ℝ (fun y => ∑ j,pullMetric f y i j*g.field y j) _
        exact DifferentiableAt.sum fun j _ => (entries i j).mul (differentiableAt_pi.mp dg j)
      have div := killing_flux_div (pullMetric f) g entries (Filter.Eventually.of_forall fun y i j => by
        simp only [pullMetric,mul_apply,transpose_apply,mul_comm])
      change vectorDiv (piolaFlux angularSphere flux) q=_
      rw [piola_divergence (angular_sphere_smooth ht) dw,chartJac_eq ((angular_sphere_smooth ht).differentiableAt (by norm_num)),angular_sphere_determinant ht,div]
      exact congrArg ((q 0)^2* ·) sl
  have dz : (fun t => B (angularSection t) 2) =ᶠ[𝓝 u] fun t => k*arcCurrent X t := by
    filter_upwards [(section_deriv u).continuousAt.eventually data] with t h
    let q := angularSection t
    have cc := h.1.differentiableAt (by norm_num)
    have comp : P ∘ angularSection=X := funext fun v => congrArg f (section_value v)
    have d2 := cc.hasFDerivAt.comp_hasDerivAt t (section_deriv t)
    rw [comp] at d2
    have vel : fderiv ℝ P q (basisVector 2)=arcVelocity X t := funext fun i => (hasDerivAt_pi.mp d2 i).deriv.symm
    rw [h.2.2.2.2.2.1]
    change (1-t^2)*dot (fderiv ℝ P q (basisVector 2)) (K q)=_
    rw [vel]
    have px : P q=X t := congrFun comp t
    simp [K,px,arcCurrent,axis_rotation_field,dot,Fin.sum_univ_three]; ring
  filter_upwards [(section_deriv u).continuousAt.eventually (eventually_eventually_nhds.mpr data),dz.eventuallyEq_nhds] with t neighborhood matchCurrent
  let q := angularSection t
  obtain ⟨cp,hr,ht,_,_,_,h0,h1,div⟩ := neighborhood.self_of_nhds
  have dp := cp.differentiableAt (by norm_num)
  have hH : DifferentiableAt ℝ H q := ((differentiableAt_pi.mp dp 0).pow 2).add ((differentiableAt_pi.mp dp 1).pow 2)
  have d0 := ((((pr 0).hasFDerivAt (x:=q)).mul_const η).mul_const (k^2)).mul hH.hasFDerivAt
  have wpos : 0<1-(q 2)^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+q 2 by linarith only [ht.1])]
  have w : HasFDerivAt (fun a : V => (1-(a 2)^2)⁻¹) _ q := (hasDerivAt_inv wpos.ne').comp_hasFDerivAt q ((by simpa only [sq] using (((pr 2).hasFDerivAt (x:=q)).mul ((pr 2).hasFDerivAt (x:=q))).const_sub (1:ℝ)))
  have d1 := w.mul (hH.hasFDerivAt.const_mul (k^2))
  have b₀ := (show (fun z => B z 0) =ᶠ[𝓝 q] b0 from neighborhood.mono fun z hz => hz.2.2.2.1).fderiv_eq (𝕜:=ℝ)
  have b₁ := (show (fun z => B z 1) =ᶠ[𝓝 q] b1 from neighborhood.mono fun z hz => hz.2.2.2.2.1).fderiv_eq (𝕜:=ℝ)
  have row0 : partialD 0 (fun z => B z 0) q=3*η*k^2*H q := by
    unfold partialD; rw [b₀,show fderiv ℝ b0 q=_ from d0.fderiv]
    change q 0*η*k^2*partialD 0 H q+H q*(k^2*(η*(basisVector (n:=3) 0 0)))=_
    rw [show basisVector (n:=3) 0 0=1 by rfl]; linear_combination η*k^2*h0
  have row1 : partialD 1 (fun z => B z 1) q=0 := by
    unfold partialD; rw [b₁,show fderiv ℝ b1 q=_ from d1.fderiv]
    change (1-(q 2)^2)⁻¹*(k^2*partialD 1 H q)+(k^2*H q)*(_ : ℝ)=0
    simp [pr,basisVector,ContinuousLinearMap.comp_apply]
    exact Or.inr (Or.inr h1)
  have dec : DifferentiableAt ℝ (fun z => B z 2) q := by
    have dcol : DifferentiableAt ℝ (fun z => fderiv ℝ P z (basisVector 2)) q :=
      ((cp.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    have dK : DifferentiableAt ℝ K q := by
      apply differentiableAt_pi.mpr; intro i; fin_cases i <;> simp [K,axis_rotation_field]
      exact (differentiableAt_pi.mp dp 1).const_mul _
      exact (differentiableAt_pi.mp dp 0).const_mul _
    have product := (differentiableAt_const (1:ℝ)).sub (((pr 2).differentiableAt (x:=q)).pow 2)
    apply (product.mul (DifferentiableAt.sum (u:=Finset.univ) (fun i _ => (differentiableAt_pi.mp dcol i).mul (differentiableAt_pi.mp dK i)))).congr_of_eventuallyEq
    exact neighborhood.mono fun z hz => hz.2.2.2.2.2.1
  change ∑ i : Fin 3,partialD i (fun z => B z i) q=(q 0)^2*L at div
  rw [Fin.sum_univ_three,row0,row1] at div
  have finalRow : fderiv ℝ (fun z => B z 2) q (basisVector 2)=L-3*η*k^2*H q := by
    change 3*η*k^2*H q+0+partialD 2 (fun z => B z 2) q=1^2*L at div
    change partialD 2 (fun z => B z 2) q=_; linarith only [div]
  have current := ((dec.hasFDerivAt.comp_hasDerivAt t (section_deriv t)).congr_of_eventuallyEq matchCurrent.symm).const_mul k⁻¹
  have px : P q=X t := congrArg f (section_value t)
  have hval : H q=arcRadiusSq X t := by simp only [H,px,arcRadiusSq]
  simpa only [←mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] using
    (show HasDerivAt (fun z => k⁻¹*(k*arcCurrent X z)) (L/k-3*η*k*arcRadiusSq X t) t by
      convert current using 1
      rw [finalRow,hval]; field_simp [hk.ne']; ring)

end
end Ericksen.Plane
