import Ericksen.MeridianEulerRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian

/-- Cartesian material representative of radius and height at zero longitude. -/
def meridianEmbedding : P →L[ℝ] V :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,0,ContinuousLinearMap.proj 1]

/-- Radius and height of an actual target Cartesian point. -/
def cylindricalReading (x : V) : P := ![Real.sqrt ((x 0)^2+(x 1)^2),x 2]

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

/-- The angular drift cancels from the target projected derivative of
the normalized Euler field, at every off-axis target point. -/
theorem cylindrical_euler_projection {x : V} (positive : 0<(x 0)^2+(x 1)^2) (κ η : ℝ) :
    DifferentiableAt ℝ cylindricalReading x ∧
    fderiv ℝ cylindricalReading x (x+η • (Meridian.axisRotation κ).field x)=cylindricalReading x := by
  have d (i : Fin 3) := (pr i).hasFDerivAt (x:=x)
  have h := ((d 0).mul (d 0)).add ((d 1).mul (d 1))
  have hx : 0<x 0*x 0+x 1*x 1 := by simpa only [sq] using positive
  have root := (Real.hasDerivAt_sqrt hx.ne').comp_hasFDerivAt x h
  let L := (1/(2*Real.sqrt (x 0*x 0+x 1*x 1))) •
    (x 0 • pr 0+x 0 • pr 0+(x 1 • pr 1+x 1 • pr 1))
  have D : HasFDerivAt cylindricalReading (ContinuousLinearMap.pi (![L,pr 2] : Fin 2 → V →L[ℝ] ℝ)) x := by
    apply hasFDerivAt_pi.mpr; intro i; fin_cases i
    · change HasFDerivAt (fun z : V => Real.sqrt ((z 0)^2+(z 1)^2)) L x
      simpa only [Function.comp_def,L,pr,ContinuousLinearMap.proj_apply,sq] using root
    · exact d 2
  refine ⟨D.differentiableAt,?_⟩
  rw [D.fderiv,Meridian.axis_rotation_field]
  ext i; fin_cases i
  · simp [cylindricalReading,pr,sq,L]
    field_simp [(Real.sqrt_pos.mpr hx).ne']
    change x 0*(x 0+ -(η*(κ*x 1)))+x 0*(x 0+ -(η*(κ*x 1)))+(x 1*(x 1+η*(κ*x 0))+x 1*(x 1+η*(κ*x 0)))=_
    linear_combination -2*Real.sq_sqrt hx.le
  · simp [cylindricalReading,pr]; rfl

/-- A meridian map read from a Cartesian placement satisfies the
interior Euler identity when that placement matches Euler plus an axial
rotation drift. This uses agreement on the material meridian germ. -/
theorem placed_meridian_euler {G : P → P} {f : V → V} {p : P} (κ η : ℝ)
    (df : DifferentiableAt ℝ f (meridianEmbedding p))
    (regular : 0<(f (meridianEmbedding p) 0)^2+(f (meridianEmbedding p) 1)^2)
    (matchEuler : fderiv ℝ f (meridianEmbedding p) (meridianEmbedding p)=
      f (meridianEmbedding p)+η • (Meridian.axisRotation κ).field (f (meridianEmbedding p)))
    (agree : G =ᶠ[𝓝 p] cylindricalReading ∘ f ∘ meridianEmbedding) :
    DifferentiableAt ℝ G p ∧ fderiv ℝ G p p=G p := by
  obtain ⟨cd,read⟩ := cylindrical_euler_projection regular κ η
  have fc := df.comp p meridianEmbedding.differentiableAt
  have comp : DifferentiableAt ℝ (cylindricalReading ∘ f ∘ meridianEmbedding) p := cd.comp p fc
  refine ⟨comp.congr_of_eventuallyEq agree,?_⟩
  rw [agree.fderiv_eq,fderiv_comp p cd fc,fderiv_comp p df meridianEmbedding.differentiableAt,
    meridianEmbedding.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,matchEuler,read,Function.comp_apply] using agree.self_of_nhds.symm

/-- A local physical realization of a shared centered quotient at one
positive-radius point. Each Cartesian motion identity is imposed on
a neighborhood; agreement with the quotient is on the meridian slice. -/
structure RealizedMeridianMark (d : V) (G : P → P) (κ : ℝ) (p : P) where
  frame : BasedFrame d
  drift : ℝ
  mark : frame.chart.base.coords=meridianEmbedding p
  offAxis : 0<(placed frame.chart (meridianEmbedding p) 0)^2+(placed frame.chart (meridianEmbedding p) 1)^2
  rotation : ∀ᶠ x in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) x ((Meridian.axisRotation 1).field x)=(Meridian.axisRotation κ).field (placed frame.chart x)
  dilation : ∀ᶠ x in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) x x=placed frame.chart x+drift • (Meridian.axisRotation κ).field (placed frame.chart x)
  agreement : G =ᶠ[𝓝 p] cylindricalReading ∘ placed frame.chart ∘ meridianEmbedding

private theorem embedded_arc (s : ℝ) : angularSphere (angularSection s)=meridianEmbedding (unitMeridian s) := by
  ext i; fin_cases i <;> simp [angularSphere,angularSection,meridianEmbedding,unitMeridian,cyl]

private theorem arc_cont : Continuous unitMeridian := by
  apply continuous_pi; intro i; fin_cases i
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact continuous_id

/-- Readings on all positive-radius meridian germs give the actual
angular marks on the unit arc, including their shared scalar profiles. -/
theorem realized_angular_mark {d : V} {G : P → P} {κ u : ℝ}
    (a : RealizedMeridianMark d G κ (unitMeridian u)) (v : V) (hr : 0<v 0) (ht : v 2∈Ioo (-1:ℝ) 1)
    (value : placed a.frame.chart (meridianEmbedding (unitMeridian u))=angularSphere v) :
    Nonempty (PhysicalAngularMark d (meridianNormProfile G) (meridianLatitude G) κ u) := by
  refine ⟨⟨a.frame,a.drift,v,a.mark.trans (embedded_arc u).symm,hr,ht,(embedded_arc u).symm ▸ value,a.rotation,a.dilation,?_⟩⟩
  filter_upwards [arc_cont.continuousAt.eventually a.agreement] with s h
  let z := placed a.frame.chart (meridianEmbedding (unitMeridian s))
  change G (unitMeridian s)=cylindricalReading z at h
  rw [embedded_arc]
  have n : meridianNormProfile G s=dot z z := by
    simp [meridianNormProfile,h,cylindricalReading,dot,Fin.sum_univ_three,Real.sq_sqrt (add_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1)))]
    ring
  have sq : 0≤dot z z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  change meridianNormProfile G s=normRadius z^2 ∧ meridianLatitude G s=axialCosine z
  refine ⟨by rw [n,normRadius,Real.sq_sqrt sq],?_⟩
  simp [meridianLatitude,n,h,cylindricalReading,axialCosine,normRadius]

/-- Every off-axis Cartesian point admits regular spherical parameters.
Only existence of the longitude is used. -/
theorem off_axis_spherical_parameters (x : V) (h : 0<(x 0)^2+(x 1)^2) :
    ∃ v : V,0<v 0 ∧ v 2∈Ioo (-1:ℝ) 1 ∧ x=angularSphere v := by
  let w : ℂ := ⟨x 0,x 1⟩
  have wn : 0<‖w‖ := by
    rw [Complex.norm_def]
    apply Real.sqrt_pos.mpr
    simpa [Complex.normSq_apply,w,sq] using h
  let p : P := ![‖w‖,x 2]
  have nz : p≠0 := by intro bad; have z : ‖w‖=0 := congrFun bad 0; exact wn.ne' z
  obtain ⟨ρ,pr,u,hu,eq⟩ := unit_meridian_ray (p:=p) (norm_nonneg w) nz
  have row := congrFun eq 0
  change ‖w‖=ρ*Real.sqrt (1-u^2) at row
  have ht : 0<Real.sqrt (1-u^2) := pos_of_mul_pos_right (row ▸ wn) pr.le
  have width := Real.sqrt_pos.mp ht
  have inner : u∈Ioo (-1:ℝ) 1 := by constructor <;> nlinarith only [width,hu.1,hu.2]
  let v : V := ![ρ,w.arg,u]
  refine ⟨v,pr,inner,?_⟩
  ext i; fin_cases i
  · change x 0=ρ*Real.sqrt (1-u^2)*Real.cos w.arg
    rw [←row,Complex.cos_arg (norm_pos_iff.mp wn)]
    change x 0=‖w‖*(x 0/‖w‖)
    field_simp [wn.ne']
  · change x 1=ρ*Real.sqrt (1-u^2)*Real.sin w.arg
    rw [←row,Complex.sin_arg]
    change x 1=‖w‖*(x 1/‖w‖)
    field_simp [wn.ne']
  · exact congrFun eq 1

/-- A continuous injective centered closed-half-plane quotient with
axis preservation and normalized physical realizations at every
positive-radius point has constant radial and axial scales on the
entire closed half-plane. -/
theorem realized_meridian_scales {d : V} (G : P → P) (κ : ℝ) (hk : 0<κ)
    (ct : ContinuousOn G {p | 0≤p 0}) (inj : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (half : MapsTo G {p | 0≤p 0} {p | 0≤p 0})
    (axis : ∀ z : ℝ,G ![0,z] 0=0)
    (marks : ∀ p : P,0<p 0 → Nonempty (RealizedMeridianMark d G κ p)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0≤p 0 → G p=![Real.sqrt α*p 0,p 1/(κ*α)] := by
  apply euler_physical_meridian_scales G κ hk ct inj center half axis
  · intro p hp
    obtain ⟨a⟩ := marks p hp
    have df : DifferentiableAt ℝ (placed a.frame.chart) a.frame.chart.base.coords :=
      (a.frame.chart.smooth.contDiffAt (a.frame.chart.openSource.mem_nhds a.frame.chart.hasBase)).differentiableAt (by norm_num)
    have law := a.dilation.self_of_nhds
    rw [a.mark] at df law
    exact placed_meridian_euler κ a.drift df a.offAxis law a.agreement
  · intro u hu
    have rad : 0<unitMeridian u 0 := Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith only [hu.1])])
    obtain ⟨a⟩ := marks _ rad
    obtain ⟨v,vr,vt,val⟩ := off_axis_spherical_parameters _ a.offAxis
    exact realized_angular_mark a v vr vt val

end
end Ericksen.Plane
