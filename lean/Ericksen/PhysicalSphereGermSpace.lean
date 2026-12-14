import Ericksen.BoundedProperInverseBall
import Ericksen.ExteriorPhysicalSection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}
local notation "𝒢" => AmbientGerm (Subtype.val : 𝕊 → V)

/-- A measured incompressible chart realizes a full ambient inverse germ at
the given spatial sphere point with the prescribed proper generators. -/
def realizesSphereInverse {d : V} (D Y : Generator 1) (z : 𝒢) (f : BasedFrame d) : Prop :=
  f.point=z.base.1 ∧ z.value=↑(inverseCoord f.chart) ∧
  ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)

/-- The locus of actual matched inverse germs inside the space of all
ambient analytic germs over the sphere. -/
def realizedSphereInverses (d : V) (D Y : Generator 1) : Set 𝒢 :=
  {z | ∃ f : BasedFrame d,realizesSphereInverse D Y z f}

/-- A single physical chart at a sphere mark gives a point of the
analytic germ space whose value is its actual inverse germ. -/
theorem physical_inverse_seed {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (f : BasedFrame d) (hx : dot f.point f.point=1)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∃ z : 𝒢,realizesSphereInverse D Y z f := by
  have an:=inverse_analytic_at_mark (isolated_both_rulers pos inj).1 pos inj f
  exact ⟨⟨⟨f.point,hx⟩,↑(inverseCoord f.chart),_,an,rfl⟩,rfl,rfl,push⟩

/-- A uniform open cap of jointly realized analytic germs around each
marked germ admitting a representative in the specified bracket band.
The same ambient analytic inverse represents the whole cap. -/
theorem uniform_realized_sphere_caps {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (M : ℝ) (hm : 0≤M) :
    ∃ r>0,∀ (D Y : Generator 1) (z : 𝒢) (f : BasedFrame d),realizesSphereInverse D Y z f →
      ‖brackets f.state‖≤M → ∃ F : V → V,AnalyticOnNhd ℝ F (ball z.base.1 r) ∧
        sheet F z.base=z ∧ ∀ x∈ball z.base r,sheet (mark:=(Subtype.val : 𝕊 → V)) F x∈realizedSphereInverses d D Y := by
  obtain ⟨r,pr,extend⟩:=bounded_proper_inverse_ball d pos inj M hm
  refine ⟨r,pr,fun D Y z f ⟨pt,read_,push⟩ hb=>?_⟩
  obtain ⟨F,an,eq,each⟩:=extend f D Y hb push
  rw [pt] at an eq each
  refine ⟨F,an,sheet_eq z F (an _ (mem_ball_self pr)) (read_.trans eq.germ_eq.symm),fun x hx=>?_⟩
  obtain ⟨g,mark,inv,motion⟩:=each x.val hx
  exact ⟨g,by simpa using mark,((sheet_graph F (an _ hx) (inverseCoord g.chart) univ).mpr
    ⟨mem_univ _,EventuallyEq.of_eq inv.symm⟩).2,motion⟩

/-- Physically realized matched inverse germs form an open locus in the
analytic germ space. The radius may depend on the representative. -/
theorem realized_sphere_inverses_open {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) : IsOpen (realizedSphereInverses d D Y) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨f,hf⟩
  obtain ⟨r,pr,cap⟩:=uniform_realized_sphere_caps pos inj _ (norm_nonneg (brackets f.state))
  obtain ⟨F,an,seed,each⟩:=cap D Y z f hf le_rfl
  have inside : z∈graph F (ball z.base r):=by
    apply Eq.subst (motive:=fun w=>w∈graph F (ball z.base r)) seed
    exact (sheet_graph F (an _ (mem_ball_self pr)) _ _).mpr ⟨mem_ball_self pr,EventuallyEq.rfl⟩
  filter_upwards [(graph_open F isOpen_ball).mem_nhds inside] with w hw
  rw [←sheet_eq w F (an _ hw.1) hw.2]
  exact each _ hw.1

/-- Projection of the physical inverse-germ space to the unit sphere. -/
def inverseSphereProjection (d : V) (D Y : Generator 1) (z : realizedSphereInverses d D Y) : 𝕊 := z.val.base

/-- Projection of the realized locus is a separated local homeomorphism,
with no covering or completeness assumption. -/
theorem inverse_sphere_local_projection {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) : IsLocalHomeomorph (inverseSphereProjection d D Y) ∧
      IsSeparatedMap (inverseSphereProjection d D Y) := by
  let op:=realized_sphere_inverses_open pos inj D Y
  exact ⟨(base_localHomeomorph continuous_subtype_val).comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    (base_separated (mark:=(Subtype.val : 𝕊 → V)) continuous_subtype_val).comp_right continuous_subtype_val Subtype.val_injective⟩

/-- For every bounded representative there is a continuous local section
on the same radius cap, landing entirely in the physical germ space. -/
theorem physical_cap_sections {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) :
    ∃ r>0,∀ (D Y : Generator 1) (z : realizedSphereInverses d D Y) (f : BasedFrame d),
      realizesSphereInverse D Y z.val f → ‖brackets f.state‖≤M →
      ∃ s : 𝕊 → realizedSphereInverses d D Y,ContinuousOn s (ball z.val.base r) ∧ s z.val.base=z ∧
        ∀ x∈ball z.val.base r,inverseSphereProjection d D Y (s x)=x := by
  classical
  obtain ⟨r,pr,cap⟩:=uniform_realized_sphere_caps pos inj M hm
  refine ⟨r,pr,fun D Y z f hf hb=>?_⟩
  obtain ⟨F,an,base,each⟩:=cap D Y z.val f hf hb
  let s (x : 𝕊) : realizedSphereInverses d D Y:=if h : x∈ball z.val.base r then ⟨sheet F x,each x h⟩ else z
  have member (x : 𝕊) (hx : x∈ball z.val.base r) : (s x).val=sheet F x:=by simp only [s,dif_pos hx]
  refine ⟨s,?_,Subtype.ext ((member _ (mem_ball_self pr)).trans base),fun x hx=>?_⟩
  · intro x hx
    apply IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    exact (((sheet_continuousOn (mark:=(Subtype.val : 𝕊 → V)) continuous_subtype_val F).mono (fun x hx=>an _ hx)).congr member) x hx
  · change (s x).val.base=x
    rw [member x hx,sheet_base]
end
end Ericksen.Plane.Dilation
