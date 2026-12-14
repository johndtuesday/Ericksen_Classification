import Ericksen.PlaneFlatness
import Ericksen.PlaneClassification

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- Extension of the plane coefficient independent of the axial parameter. -/
def planeValue (w : ℝ → ℝ → ℝ) (z : V) := w (z 0) (z 1)

/-- Exact geometric coordinate input used to finish the F5 identification. Both Gram matrices are those of actual Cartesian maps. -/
structure PrincipalCoordinates (c : Chart) where
  params : V → V
  mark : V
  based : params mark=c.base.coords
  w : ℝ → ℝ → ℝ
  a : ℝ
  b : ℝ
  E : ℝ
  positive_a : 0<a
  positive_b : 0<b
  unequal : a≠b
  volume : a*b*E=1
  smooth : ∀ᶠ z in 𝓝 mark,ContDiffAt ℝ ∞ params z ∧ ContDiffAt ℝ ∞ (planeValue w) z ∧ 0<planeValue w z
  source : pullMetric params =ᶠ[𝓝 mark] principalMetric w 1 1 1
  current : pullMetric (placed c ∘ params) =ᶠ[𝓝 mark] principalMetric w a b E

private theorem twice_scale {f : V → ℝ} {z : V} (h : ∀ᶠ u in 𝓝 z,ContDiffAt ℝ ∞ f u) (k : ℝ) (i : Fin 3) :
    pd i (pd i (fun x => k*f x)) z=k*pd i (pd i f) z := by
  have first {p : V → ℝ} {x : V} (hp : DifferentiableAt ℝ p x) :
      pd i (fun y => k*p y) x=k*pd i p x := by simp [pd,fderiv_const_mul hp]
  rw [pd_congr (h.mono fun x hx => first (hx.differentiableAt (by simp))),first ((pd_smooth h.self_of_nhds i).differentiableAt (by simp))]

private theorem axial_zero (w : ℝ → ℝ → ℝ) {z : V} (h : DifferentiableAt ℝ (planeValue w) z) :
    pd 2 (planeValue w) z=0 := by
  let g (t : ℝ) := z+t • basisVector (n:=3) 2
  have dg : HasDerivAt g (basisVector 2) 0 := by simpa [g] using ((hasDerivAt_id (0:ℝ)).smul_const (basisVector (n:=3) 2)).const_add z
  have gz : g 0=z := by simp [g]
  have eq : planeValue w ∘ g=fun _ => planeValue w z := by funext t; simp [g,planeValue,basisVector]
  have law:=((gz.symm ▸ h).hasFDerivAt.comp_hasDerivAt 0 dg).deriv
  rw [eq,deriv_const',gz] at law; exact law.symm

/-- One Euclidean development with the indicated normalized planar metric satisfies its weighted scalar curvature equation. -/
theorem normalized_metric_flat {F : V → V} {w : ℝ → ℝ → ℝ} {z : V} {a b E : ℝ}
    (pa : 0<a) (pb : 0<b) (pe : E≠0)
    (s : ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ (planeValue w) x ∧ 0<planeValue w x)
    (metric : pullMetric F =ᶠ[𝓝 z] principalMetric w a b E) :
    b^2*pd 0 (pd 0 (planeValue w)) z+a^2*pd 1 (pd 1 (fun x => (planeValue w x)⁻¹)) z=0 := by
  let W:=planeValue w; let A:=fun x => a^2*(W x)⁻¹; let B:=fun x => b^2*W x
  have inv := s.mono fun x h => h.2.1.inv h.2.2.ne'
  have wz:=s.self_of_nhds.2
  have hz:=axial_zero w (wz.1.differentiableAt (by simp))
  have azi : pd 2 (fun x => (W x)⁻¹) z=0 := by
    change pd 2 (planeValue (fun x y => (w x y)⁻¹)) z=0
    exact axial_zero _ (inv.self_of_nhds.differentiableAt (by simp))
  have scale (k : ℝ) (f : V → ℝ) (d : DifferentiableAt ℝ f z) :
      pd 2 (fun x => k*f x) z=k*pd 2 f z := by simp [pd,fderiv_const_mul d]
  have eq:=area_plane_flatness F z A B (E^2) (a^2*b^2) (s.mono fun _ h => h.1)
    ((differentiableAt_const _).mul (inv.self_of_nhds.differentiableAt (by simp)))
    ((differentiableAt_const _).mul (wz.1.differentiableAt (by simp)))
    (mul_ne_zero (pow_ne_zero _ pa.ne') (inv_ne_zero wz.2.ne')) (mul_ne_zero (pow_ne_zero _ pb.ne') wz.2.ne') (pow_ne_zero _ pe)
    (metric.mono fun x hx => by
      rw [hx]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,B,W,planeValue,principalMetric,Matrix.diagonal,div_eq_mul_inv])
    (s.mono fun x h => by change a^2*(W x)⁻¹*(b^2*W x)=_; field_simp [show W x≠0 from h.2.2.ne']; ring)
    (by rw [show pd 2 A z=_ from scale _ _ (inv.self_of_nhds.differentiableAt (by simp)),azi,mul_zero])
    (by rw [show pd 2 B z=_ from scale _ _ (wz.1.differentiableAt (by simp)),hz,mul_zero])
  rw [show pd 0 (pd 0 B) z=_ from twice_scale (s.mono fun _ h => h.2.1) _ 0,
    show pd 1 (pd 1 A) z=_ from twice_scale inv _ 1] at eq
  exact eq

/-- Both scalar curvatures vanish separately on a neighborhood, by flatness of the two actual developments at distinct planar stretches. -/
theorem principal_second_derivatives {c : Chart} (p : PrincipalCoordinates c) :
    ∀ᶠ x in 𝓝 p.mark,pd 0 (pd 0 (planeValue p.w)) x=0 ∧
      pd 1 (pd 1 (fun z => (planeValue p.w z)⁻¹)) x=0 := by
  have src : ∀ᶠ z in 𝓝 p.mark,p.params z∈c.source :=
    p.smooth.self_of_nhds.1.continuousAt.tendsto.eventually (p.based.symm ▸ c.openSource.mem_nhds c.hasBase)
  have target := (p.smooth.and src).mono fun x h =>
    And.intro ((c.smooth.contDiffAt (c.openSource.mem_nhds h.2)).comp x h.1.1) h.1.2
  have he : p.E≠0 := by intro bad; have h:=p.volume; rw [bad,mul_zero] at h; norm_num at h
  have distinct : p.a^2≠p.b^2 := by intro e; exact p.unequal (by nlinarith [p.positive_a,p.positive_b])
  filter_upwards [eventually_eventually_nhds.mpr p.smooth,eventually_eventually_nhds.mpr target,
    eventually_eventually_nhds.mpr p.source,eventually_eventually_nhds.mpr p.current] with x h k s d
  apply separate_curvatures (d₁:=p.a^2) (d₂:=p.b^2) distinct
  · simpa using normalized_metric_flat (a:=1) (b:=1) (E:=1) zero_lt_one zero_lt_one one_ne_zero h s
  · exact normalized_metric_flat p.positive_a p.positive_b he k d

private theorem slice_second (f : V → ℝ) (L : ℝ → V) (i : Fin 3) (x : ℝ)
    (dL : ∀ t,HasDerivAt L (basisVector i) t)
    (sf : ∀ᶠ z in 𝓝 (L x),ContDiffAt ℝ ∞ f z) (eq : pd i (pd i f) (L x)=0) :
    DifferentiableAt ℝ (f ∘ L) x ∧ DifferentiableAt ℝ (deriv (f ∘ L)) x ∧ deriv (deriv (f ∘ L)) x=0 := by
  have first {t} (h : ContDiffAt ℝ ∞ f (L t)) := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dL t)
  have gd : deriv (f ∘ L) =ᶠ[𝓝 x] (pd i f ∘ L) := ((dL x).continuousAt.tendsto.eventually sf).mono fun t ht => (first ht).deriv
  have second:=((pd_smooth sf.self_of_nhds i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (dL x)
  exact ⟨(first sf.self_of_nhds).differentiableAt,second.differentiableAt.congr_of_eventuallyEq gd,gd.deriv_eq.trans (second.deriv.trans eq)⟩

/-- Actual F5 agreement from the area-normalized principal chart; its scalar curvature equations, exponential developments, motions and family witnesses are all derived. -/
theorem axial_of_principal_coordinates {c : Chart} (p : PrincipalCoordinates c)
    (nonaff : ∀ L : V →L[ℝ] V,∀ k : V,¬placed c =ᶠ[𝓝 c.base.coords] fun x => L x+k) :
    AxialDevelopment c p.params p.mark p.a p.b p.E := by
  let o:=p.mark
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp ((eventually_eventually_nhds.mpr p.smooth).and (principal_second_derivatives p))
  let I:=Metric.ball (o 0) r; let J:=Metric.ball (o 1) r
  have mem {x y} (hx : x∈I) (hy : y∈J) : (![x,y,o 2] : V)∈Metric.ball o r := by
    rw [Metric.mem_ball,dist_pi_lt_iff hr]; intro i; fin_cases i; exact hx; exact hy; simpa using hr
  apply axial_of_principal_rectangle c p.params o p.based (p.smooth.self_of_nhds.1.of_le (by decide)) nonaff p.w p.a p.b p.E
    p.positive_a p.positive_b p.volume p.source p.current (I:=I) (J:=J) Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _)
    (convex_ball _ _) (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)
  · exact fun _ hx _ hy => (ball (mem hx hy)).1.self_of_nhds.2.2
  · intro y hy x hx
    let L (t : ℝ) : V := ![t,y,o 2]
    have dL (t) : HasDerivAt L (basisVector 0) t := by apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [L,basisVector] <;> first | exact hasDerivAt_id' t | exact hasDerivAt_const t _
    have h:=ball (mem hx hy)
    exact slice_second (planeValue p.w) L 0 x dL (h.1.mono fun _ s => s.2.1) h.2.1
  · intro x hx y hy
    let L (t : ℝ) : V := ![x,t,o 2]
    have dL (t) : HasDerivAt L (basisVector 1) t := by apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [L,basisVector] <;> first | exact hasDerivAt_id' t | exact hasDerivAt_const t _
    have h:=ball (mem hx hy)
    exact slice_second (fun z => (planeValue p.w z)⁻¹) L 1 y dL (h.1.mono fun _ s => s.2.1.inv s.2.2.ne') h.2.2

theorem listed_of_principal_coordinates {c : Chart} (p : PrincipalCoordinates c)
    (nonaff : ∀ L : V →L[ℝ] V,∀ k : V,¬placed c =ᶠ[𝓝 c.base.coords] fun x => L x+k) :
    ∃ (A M K E R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E=1),
      listedFamily c (.logCylinder A M K E R₀ hA hR vol) :=
  listed_of_axial (axial_of_principal_coordinates p nonaff)

end
end Ericksen.Plane
