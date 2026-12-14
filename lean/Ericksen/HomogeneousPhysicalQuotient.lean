import Ericksen.SphericalQuotientVolume
import Ericksen.HomogeneousNormPressure

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- Unit-radius, zero-longitude section indexed by axial cosine. -/
def angularSection (u : ℝ) : V := ![1,0,u]

/-- Degree-two angular Laplacian on a radial squared norm profile. -/
def angularNormOperator (N : ℝ → ℝ) (u : ℝ) :=
  6*N u + deriv (fun t => (1-t^2)*deriv N t) u

/-- A physical based frame at an interior angular label with normalized
Euler and Killing matches and a common spherical quotient germ. The
longitude can vary with all three material parameters. -/
structure AngularPhysicalChart (d : V) (N y : ℝ → ℝ) (κ u : ℝ) where
  frame : BasedFrame d
  drift : ℝ
  longitude : V → ℝ
  mark : frame.chart.base.coords=angularSphere (angularSection u)
  rotation : ∀ᶠ z in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) z ((Meridian.axisRotation 1).field z)=(Meridian.axisRotation κ).field (placed frame.chart z)
  dilation : ∀ᶠ z in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) z z=placed frame.chart z+drift • (Meridian.axisRotation κ).field (placed frame.chart z)
  smoothLongitude : DifferentiableAt ℝ longitude (angularSection u)
  agreement : placed frame.chart ∘ angularSphere =ᶠ[𝓝 (angularSection u)] angularSphere ∘ angularTransfer N y longitude

/-- Agreement with the spherical placement on an open parameter germ
identifies its squared norm on a Cartesian neighborhood. -/
theorem physical_spherical_norm_germ (f : V → V) (N y : ℝ → ℝ) (φ : V → ℝ) {q : V}
    (hr : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) (ht : y (q 2)∈Ioo (-1:ℝ) 1) (pos : 0<N (q 2))
    (cn : ContinuousAt N (q 2)) (cy : ContinuousAt y (q 2))
    (agreement : f ∘ angularSphere =ᶠ[𝓝 q] angularSphere ∘ angularTransfer N y φ) :
    (fun p => dot (f p) (f p)) =ᶠ[𝓝 (angularSphere q)] homogeneousNormField N := by
  rw [←angular_sphere_map_nhds hr hu]
  change ∀ᶠ p in 𝓝 q, dot (f (angularSphere p)) (f (angularSphere p))=homogeneousNormField N (angularSphere p)
  have c := continuousAt_apply (π:=fun _ : Fin 3 => ℝ) (x:=q) (i:=2)
  filter_upwards [agreement,(continuousAt_apply (x:=q) (i:=0)).eventually (lt_mem_nhds hr),
    c.eventually (isOpen_Ioo.mem_nhds hu),(cn.comp (f:=fun p : V => p 2) c).eventually (lt_mem_nhds pos),
    (cy.comp (f:=fun p : V => p 2) c).eventually (isOpen_Ioo.mem_nhds ht)] with p hp hr hu hn hy
  change f (angularSphere p)=angularSphere (angularTransfer N y φ p) at hp
  change 0<N (p 2) at hn
  have sr := angular_sphere_readings hr hu
  have tr := angular_sphere_readings (q:=angularTransfer N y φ p) (mul_pos hr (Real.sqrt_pos.mpr hn)) hy
  have sq (v : V) : normRadius v^2=dot v v := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [hp,←sq,tr.1,homogeneousNormField,sr.1,sr.2]
  change (p 0*Real.sqrt (N (p 2)))^2=_
  rw [mul_pow,Real.sq_sqrt hn.le]

private theorem lap_germ {f g : V → ℝ} {x : V} (h : f =ᶠ[𝓝 x] g) :
    shearLaplacian f =ᶠ[𝓝 x] shearLaplacian g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with p hp
  apply Finset.sum_congr rfl; intro i _
  have dg : partialD i f =ᶠ[𝓝 p] partialD i g := by
    filter_upwards [eventually_eventually_nhds.mpr hp] with z hz
    exact DFunLike.congr_fun (show f =ᶠ[𝓝 z] g from hz).fderiv_eq _
  exact DFunLike.congr_fun dg.fderiv_eq _

private theorem section_cont (u : ℝ) : ContinuousAt angularSection u := by
  apply continuousAt_pi.mpr; intro i; fin_cases i
  exact continuousAt_const
  exact continuousAt_const
  exact continuousAt_id

set_option maxHeartbeats 650000 in
/-- From physical equilibrium, spectrum, matched symmetries and chart
agreement, the angular forcing is locally constant on the unit section;
the oriented volume derivative follows from physical incompressibility. -/
theorem physical_angular_equations {d : V} {N y : ℝ → ℝ} {κ u : ℝ} (a : AngularPhysicalChart d N y κ u)
    (hu : u∈Ioo (-1:ℝ) 1) (ht : y u∈Ioo (-1:ℝ) 1) (pos : 0<N u)
    (reg : ContDiffAt ℝ 2 N u) (dy : DifferentiableAt ℝ y u) :
    (∃ C : ℝ,angularNormOperator N =ᶠ[𝓝 u] fun _ => C) ∧
      HasDerivAt y (1/(κ*Real.sqrt (N u)^3)) u := by
  let q := angularSection u
  have hr : 0<q 0 := zero_lt_one
  obtain ⟨C,poisson⟩ := based_homogeneous_norm_poisson a.frame (Meridian.axisRotation 1) (Meridian.axisRotation κ) a.drift a.rotation a.dilation
  rw [a.mark] at poisson
  have dn := reg.differentiableAt (by norm_num)
  have eq := physical_spherical_norm_germ _ _ _ _ hr hu ht pos dn.continuousAt dy.continuousAt a.agreement
  have norm := (lap_germ eq).symm.trans poisson
  have ct := ((angular_sphere_smooth (q:=q) hu).continuousAt.comp (section_cont u))
  constructor
  · refine ⟨C,?_⟩
    filter_upwards [ct.eventually norm,isOpen_Ioo.mem_nhds hu,reg.eventually (by norm_num)] with t h ht hreg
    have rd := angular_sphere_readings (q:=angularSection t) zero_lt_one ht
    have hp : 0<normRadius (angularSphere (angularSection t)) := rd.1.symm ▸ zero_lt_one
    have ha : axialCosine (angularSphere (angularSection t))=t := rd.2
    have val := spherical_norm_laplacian N hp (ha.symm ▸ hreg)
    change shearLaplacian (homogeneousNormField N) (angularSphere (angularSection t))=C at h
    simpa only [angularNormOperator,ha] using val.symm.trans h
  · have sm := (a.frame.chart.smooth.contDiffAt (a.frame.chart.openSource.mem_nhds a.frame.chart.hasBase)).differentiableAt (by norm_num)
    obtain ⟨_,_,mark,_,v⟩ := a.frame.inc.1
    have vol := v _ mark
    have df : DifferentiableAt ℝ (placed a.frame.chart) a.frame.chart.base.coords := sm
    have det : (jac (placed a.frame.chart) a.frame.chart.base.coords).det=1 := vol
    rw [a.mark] at df det
    have rot := a.rotation.self_of_nhds
    rw [a.mark] at rot
    have rate := spherical_winding_of_rotation (q:=q) (N:=N) (y:=y) (φ:=a.longitude) hr hu ht pos dn dy a.smoothLongitude df rot a.agreement
    exact spherical_volume_from_placement (placed a.frame.chart) N y a.longitude κ (q:=q) hr hu ht pos dn dy a.smoothLongitude rate df det a.agreement

/-- Physical normalized charts covering every interior angular label
supply both scalar equations. Uniform norm bounds, regular angular data
and the two oriented pole readings then force the calibrated quotient. -/
theorem physical_homogeneous_quotient_rigidity {d : V} (N y : ℝ → ℝ) (κ : ℝ) (hk : 0<κ)
    (reg : ContDiffOn ℝ 2 N (Ioo (-1:ℝ) 1)) (dy : DifferentiableOn ℝ y (Ioo (-1:ℝ) 1))
    (interior : MapsTo y (Ioo (-1:ℝ) 1) (Ioo (-1:ℝ) 1))
    (bounds : ∃ m B : ℝ,0<m ∧ ∀ u ∈ Ioo (-1:ℝ) 1,m≤N u ∧ |N u|≤B)
    (charts : ∀ u ∈ Ioo (-1:ℝ) 1,Nonempty (AngularPhysicalChart d N y κ u))
    (ct : ContinuousOn y (Icc (-1) 1)) (south : y (-1)= -1) (north : y 1=1) :
    ∃ α γ : ℝ,0<α ∧ (∀ u ∈ Ioo (-1:ℝ) 1,N u=α+γ*u^2) ∧
      (∀ u ∈ Icc (-1:ℝ) 1,y u=u/(κ*α*Real.sqrt (α+γ*u^2))) ∧ (κ*α)^2*(α+γ)=1 := by
  obtain ⟨m,B,hm,b⟩ := bounds
  have rd (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) := (reg u hu).contDiffAt (isOpen_Ioo.mem_nhds hu)
  have eq (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) := physical_angular_equations (charts u hu).some hu (interior hu)
    (lt_of_lt_of_le hm (b u hu).1) (rd u hu) ((dy u hu).differentiableAt (isOpen_Ioo.mem_nhds hu))
  have flat (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) : HasDerivAt (angularNormOperator N) 0 u := by
    obtain ⟨c,h⟩ := (eq u hu).1
    exact (hasDerivAt_const u c).congr_of_eventuallyEq h
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (flat u hu).differentiableAt.differentiableWithinAt) (fun u hu => (flat u hu).deriv)
  apply bounded_angular_quotient_rigidity N y c κ hk reg _ ⟨m,B,hm,b⟩ ct (fun u hu => (eq u hu).2) south north
  intro u hu
  have dd : DifferentiableAt ℝ (deriv N) u :=
    (((rd u hu).fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
  have h := ((((hasDerivAt_id' u).pow 2).const_sub 1).differentiableAt.mul dd).hasDerivAt
  have hc' := hc u hu
  unfold angularNormOperator at hc'
  convert h using 1
  linarith only [hc']

end
end Ericksen.Plane
