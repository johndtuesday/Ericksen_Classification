import Ericksen.PolarFiniteRadiusBox
import Ericksen.PolarPhysicalLineTube
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped NNReal

/-- Properties of a single radius-parametrized principal arc on a set of
positive radii, including its actual Cartesian velocity and height drift. -/
def PolePrincipalArc {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3)
    (b z K : ℝ) (I : Set ℝ) (f : ℝ → V) : Prop :=
  ∀ t∈I,f t 0=t ∧ |f t 2-z|≤K*b*(b-t) ∧ HasDerivAt f (poleRadiusVelocity g j (f t)) t ∧
    HasDerivAt (fun s=>cyl (f s 0) (f s 1) (f s 2)) (poleRadialTangent (f t 1) (poleRadiusDirector g j (f t))) t

/-- Every positive inner radius is reachable from the same starting mark.
The displacement estimate is independent of the inner radius and starting azimuth. -/
theorem pole_inward_principal_arc {d c q U w S e j R K C} (g : DevelopedPolarFamily d c q U w S)
    (tube : PolePrincipalTube g e j R K C) (pk : 0≤K) {a b : ℝ} (pa : 0<a) (ab : a≤b)
    (cap : b<R) (small : K*b*b≤1/4) (θ z : ℝ) (start : |z-Real.cos e|≤1/4) :
    ∃ f : ℝ → V,f b=![b,θ,z] ∧ PolePrincipalArc g j b z K (Icc a b) f := by
  let A:=6/a
  let B:=K*b
  let l : V:=![a,θ-A*(b-a),z-B*(b-a)]
  let h : V:=![b,θ+A*(b-a),z+B*(b-a)]
  have pb:=pa.trans_le ab
  have pB : 0≤B:=mul_nonneg pk pb.le
  have bx (x : V) (hx : x∈Icc l h) : a≤x 0 ∧ x 0≤b ∧ |x 2-Real.cos e|≤1/2 := by
    have lo : z-B*(b-a)≤x 2:=hx.1 2
    have hi : x 2≤z+B*(b-a):=hx.2 2
    have width : B*(b-a)≤1/4 := (mul_le_mul_of_nonneg_left (sub_le_self b pa.le) pB).trans small
    exact ⟨hx.1 0,hx.2 0,abs_le.mpr ⟨by linarith [(abs_le.mp start).1],by linarith [(abs_le.mp start).2]⟩⟩
  obtain ⟨f,base,sol⟩:=pole_finite_radius_box (poleRadiusVelocity g j) a b θ z A B ab (by dsimp [A];positivity)
    pB l h rfl rfl (by
      intro x hx
      obtain ⟨lo,hi,slab⟩:=bx x hx
      have prop:=tube x (pa.trans_le lo) (hi.trans_lt cap) slab
      exact ⟨prop.2.1,rfl,prop.2.2.1.trans (div_le_div_of_nonneg_left (by norm_num) pa lo),
        prop.2.2.2.1.trans (mul_le_mul_of_nonneg_left hi pk)⟩)
  refine ⟨f,base,fun t ht=>?_⟩
  obtain ⟨mem,rr,_,height,ode⟩:=sol t ht
  obtain ⟨lo,hi,slab⟩:=bx _ mem
  have radial := (tube (f t) (pa.trans_le lo) (hi.trans_lt cap) slab).1
  exact ⟨rr,height,ode,pole_cartesian_principal_path g j ode (pa.trans_le lo).ne'
    (abs_pos.mp (lt_of_lt_of_le (by norm_num) radial))⟩

/-- Two actual inward arcs from the same mark agree on a common positive
interval in the tube. A compact box gives one Lipschitz constant for the comparison. -/
theorem pole_inward_arc_unique {d c q U w S e j R K C} (g : DevelopedPolarFamily d c q U w S)
    (tube : PolePrincipalTube g e j R K C) {a b : ℝ} (pa : 0<a) (cap : b<R) {f h : ℝ → V}
    (base : f b=h b)
    (arc : ∀ k∈({f,h} : Set (ℝ → V)),∀ t∈Icc a b,k t 0=t ∧ |k t 2-Real.cos e|≤1/2 ∧ HasDerivAt k (poleRadiusVelocity g j (k t)) t) :
    EqOn f h (Icc a b) := by
  let F:=poleRadiusVelocity g j
  have sf:=arc f (by simp)
  have sh:=arc h (by simp)
  have cf:=HasDerivAt.continuousOn fun t ht=>(sf t ht).2.2
  have ch:=HasDerivAt.continuousOn fun t ht=>(sh t ht).2.2
  obtain ⟨A,ba⟩:=isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨B,bb⟩:=isCompact_Icc.exists_bound_of_continuousOn ch
  let M:=max A B
  let l : V:=![a,-M,Real.cos e-1/2]
  let u : V:=![b,M,Real.cos e+1/2]
  have reg (x) (hx : x∈Icc l u) : ContDiffAt ℝ 1 F x := by
    have lo : Real.cos e-1/2≤x 2:=hx.1 2
    have hi : x 2≤Real.cos e+1/2:=hx.2 2
    exact (tube x (pa.trans_le (hx.1 0)) ((hx.2 0).trans_lt cap) (abs_le.mpr ⟨by linarith,by linarith⟩)).2.1
  obtain ⟨D,bd⟩:=isCompact_Icc.exists_bound_of_continuousOn (f:=fderiv ℝ F)
    (fun z hz=>((reg z hz).fderiv_right (m:=0) (by decide)).continuousAt.continuousWithinAt)
  let L : ℝ≥0:=⟨max D 0,le_max_right ..⟩
  have lip : LipschitzOnWith L F (Icc l u):= (convex_Icc l u).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz=>(reg z hz).differentiableAt le_rfl) (fun z hz=>(bd z hz).trans (le_max_left ..))
  have mem (x : V) (t) (ht : t∈Icc a b) (rr : x 0=t) (slab : |x 2-Real.cos e|≤1/2) (bd : ‖x‖≤M) : x∈Icc l u := by
    have ang : |x 1|≤M:=(show |x 1|≤‖x‖ from norm_le_pi_norm x 1).trans bd
    constructor <;> intro k <;> fin_cases k <;> simp [l,u] <;> linarith [ht.1,ht.2,(abs_le.mp ang).1,(abs_le.mp ang).2,(abs_le.mp slab).1,(abs_le.mp slab).2]
  exact ODE_solution_unique_of_mem_Icc_left (v:=fun _=>F) (fun _ _=>lip) cf
    (fun t ht=>((sf t (Ioc_subset_Icc_self ht)).2.2.hasDerivWithinAt))
    (fun t ht=>let m:=Ioc_subset_Icc_self ht
               mem _ t m (sf t m).1 (sf t m).2.1 ((ba t m).trans (le_max_left ..))) ch
    (fun t ht=>((sh t (Ioc_subset_Icc_self ht)).2.2.hasDerivWithinAt))
    (fun t ht=>let m:=Ioc_subset_Icc_self ht
               mem _ t m (sh t m).1 (sh t m).2.1 ((bb t m).trans (le_max_right ..))) base
end
end Ericksen.Plane.Dilation
