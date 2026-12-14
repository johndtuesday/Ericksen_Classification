import Ericksen.CanonicalPhysicalMeridian

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Phase Matrix ScrewExterior Meridian Compatibility

/-- A coherent meridian observable on the positive-radius subtype extends
to an ambient function with the same full germs at every interior label. -/
theorem extend_meridian_readings (f : Domain 0 → V) :
    ∃ F : P → V,∀ (x : Domain 0) (g : P → V),(f =ᶠ[𝓝 x] fun u => g u.val) → F =ᶠ[𝓝 x.val] g := by
  let F := fun y : P => if h : 0<y 0 then f ⟨y,h⟩ else 0
  refine ⟨F,fun x g same => ?_⟩
  let H := {y : P | 0<y 0}
  have near : ∀ᶠ u : Domain 0 in 𝓝 x,F u.val = g u.val :=
    same.mono fun u h => by simpa [F,u.property] using h
  have eq := (eventually_nhds_subtype_iff H x (fun y => F y=g y)).mp near
  have op : IsOpen H := isOpen_lt continuous_const (continuous_apply _)
  rwa [op.nhdsWithin_eq x.property] at eq

/-- Exchange material and spatial rulers and develop the entire physical
forward map on the source half-plane. The listed representatives retain
both generators and at each label furnish the same analytic Cartesian germ. -/
theorem physical_forward_meridian_representatives {d : V} (f : BasedFrame d)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) {w v r : ℝ} (pw : 0<w) (pr : 0<r)
    (mark : f.chart.base.coords=meridianEmbedding ![r,0])
    (push : forwardMatch f (axisRotation w) (axisRotation v)) :
    ∃ F : P → V,(F =ᶠ[𝓝 (![r,0]:P)] placed f.chart ∘ meridianEmbedding) ∧
      ∀ y : P,0<y 0 → ∃ h : BasedFrame (fun j => (d j)⁻¹),h.point=meridianEmbedding y ∧
        forwardMatch h (axisRotation v) (axisRotation w) ∧
        (F =ᶠ[𝓝 y] inverseCoord h.chart ∘ meridianEmbedding) := by
  let D : V := fun j => (d j)⁻¹
  have pd : ∀ j,0<D j := fun j => inv_pos.mpr (pos j)
  have ij : Function.Injective D := fun _ _ e => inj (inv_injective e)
  have spec : Spectrum D := ⟨(pd 0).ne',(pd 1).ne',(pd 2).ne',sub_ne_zero.mpr (ij.ne (by decide)),
    sub_ne_zero.mpr (ij.ne (by decide)),sub_ne_zero.mpr (ij.ne (by decide))⟩
  obtain ⟨g,geq,rev⟩ := reciprocal_matched_frame f pos inj _ _ push
  have base : g.point=meridianEmbedding ![r,0] := by
    change placed g.chart g.chart.base.coords=_
    rw [geq,(reciprocal_mark_volume _ f.inc.1).1,mark]
  obtain ⟨m,rad,param⟩ : ∃ m : PhysicalMeridian (axisRotation w) 0 g.point,
      m.radius=r ∧ ∀ y : P,m.atCoord (y 0) (y 1)=meridianEmbedding y := by
    rw [base]; exact canonical_physical_meridian pw pr
  have ns : (axisRotation w).spin≠0 := by
    rw [axial_generator_spin]; exact fun e => pw.ne' (congrFun e 2)
  have center : (axisRotation w).rotation ((axisRotation w).field 0)=0 := by
    have fixed : (axisRotation w).field 0=0 := by rw [axis_rotation_field]; ext i; fin_cases i <;> simp
    rw [fixed,map_zero]
  obtain ⟨a,start,each⟩ := physical_inverse_and_strain (fixed_spectrum_isolated_brackets D spec) pd ij
    g _ _ ns center rev m (r:=0) le_rfl m.positive
  obtain ⟨F,ext⟩ := extend_meridian_readings (fun u => (a u).1)
  have home : F =ᶠ[𝓝 (meridianBase m m.positive).val] (placed f.chart ∘ meridianEmbedding) := by
    apply ext (meridianBase m m.positive)
    filter_upwards [start] with u hu
    rw [hu]; change inverseCoord g.chart (m.atCoord _ _)=_
    rw [param u.val,geq]; rfl
  have orig : (meridianBase m m.positive).val=(![r,0]:P) := by simp only [meridianBase,rad]
  refine ⟨F,orig ▸ home,?_⟩
  intro y py
  let u : Domain 0 := ⟨y,py⟩
  obtain ⟨h,pt,pushh,_,_,ag⟩ := each u
  refine ⟨h,pt.trans (param y),pushh,ext u _ ?_⟩
  filter_upwards [ag] with j hj
  rw [hj]; change inverseCoord h.chart (m.atCoord _ _)=_
  rw [param j.val]; rfl

/-- A matched off-axis pair in normalized Cartesian poses yields a single
analytic placement value on the whole positive source meridian. Every
value has nonzero transverse part, and the full value agrees on a real
neighborhood with the original placement at longitude zero. -/
theorem physical_forward_meridian_slice {d : V} (f : BasedFrame d)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) {w v r : ℝ} (pw : 0<w) (pr : 0<r)
    (mark : f.chart.base.coords=meridianEmbedding ![r,0])
    (push : forwardMatch f (axisRotation w) (axisRotation v)) :
    ∃ F : P → V,AnalyticOnNhd ℝ F {y : P | 0<y 0} ∧
      (∀ y : P,0<y 0 → 0<(F y 0)^2+(F y 1)^2) ∧ (F =ᶠ[𝓝 (![r,0]:P)] placed f.chart ∘ meridianEmbedding) := by
  obtain ⟨F,base,rep⟩ := physical_forward_meridian_representatives f pos inj pw pr mark push
  let D : V := fun j => (d j)⁻¹
  have pd : ∀ j,0<D j := fun j => inv_pos.mpr (pos j)
  have ij : Function.Injective D := fun _ _ e => inj (inv_injective e)
  have spec : Spectrum D := ⟨(pd 0).ne',(pd 1).ne',(pd 2).ne',sub_ne_zero.mpr (ij.ne (by decide)),
    sub_ne_zero.mpr (ij.ne (by decide)),sub_ne_zero.mpr (ij.ne (by decide))⟩
  refine ⟨F,?_,?_,base⟩
  · intro y py
    obtain ⟨h,pt,_,agree⟩ := rep y py
    have an := inverse_analytic_at_mark (fixed_spectrum_isolated_brackets D spec) pd ij h
    rw [pt] at an
    exact (an.comp (meridianEmbedding.analyticAt y)).congr agree.symm
  · intro y py
    obtain ⟨h,pt,hm,agree⟩ := rep y py
    have atBase : F y=h.chart.base.coords := agree.self_of_nhds.trans (by
      change inverseCoord h.chart (meridianEmbedding y)=_
      rw [←pt]; exact congrArg Material.coords (h.chart.leftInv _ h.chart.hasBase))
    have velocity := hm.self_of_nhds
    change fderiv ℝ (placed h.chart) h.chart.base.coords ((axisRotation v).field h.chart.base.coords)
      =(axisRotation w).field h.point at velocity
    rw [←atBase,pt,axis_rotation_field,axis_rotation_field] at velocity
    apply lt_of_not_ge
    intro bad
    have x0 : F y 0=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [bad,sq_nonneg (F y 1)]) (sq_nonneg _))
    have x1 : F y 1=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [bad,sq_nonneg (F y 0)]) (sq_nonneg _))
    have zero : (![-v*(F y 1),v*(F y 0),0]:V)=0 := by rw [x0,x1]; ext j;fin_cases j <;> simp
    rw [zero,map_zero] at velocity
    exact (mul_pos pw py).ne' (congrFun velocity 1).symm

end
end Ericksen.Plane.CylinderModes
