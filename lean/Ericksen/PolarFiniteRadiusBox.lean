import Ericksen.PolarRadialVelocity
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped NNReal

/-- Coordinatewise nearest-point projection onto a closed lifted-coordinate box. -/
def poleBoxProjection (l h : V) (ord : l≤h) (x : V) : V := fun k => Set.projIcc (l k) (h k) (ord k) (x k)

/-- Clipping a lifted box is nonexpansive in the Cartesian product norm,
maps into the box, and fixes every point inside it. -/
theorem pole_box_projection_properties (l h : V) (ord : l≤h) :
    LipschitzWith 1 (poleBoxProjection l h ord) ∧
    (∀ x,poleBoxProjection l h ord x∈Icc l h) ∧ ∀ x∈Icc l h,poleBoxProjection l h ord x=x := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_,fun x=>⟨fun k=>(projIcc _ _ (ord k) (x k)).property.1,
    fun k=>(projIcc _ _ (ord k) (x k)).property.2⟩,?_⟩
  · simp only [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).2;intro k
    have le:=(LipschitzWith.projIcc (ord k)).dist_le_mul (x k) (y k)
    exact (by simpa using le : dist (poleBoxProjection l h ord x k) (poleBoxProjection l h ord y k)≤dist (x k) (y k)).trans (dist_le_pi_dist _ _ k)
  · intro x hx;ext k;exact congrArg Subtype.val (projIcc_of_mem (h:=ord k) ⟨hx.1 k,hx.2 k⟩)

/-- A C¹ field on a compact coordinate box admits a clipped Picard
trajectory through an arbitrary point for any prescribed finite time. -/
theorem pole_clipped_interval_flow (F : V → V) (l h : V) (ord : l≤h)
    (reg : ∀ x∈Icc l h,ContDiffAt ℝ 1 F x) (x : V) (a b : ℝ) (ab : a≤b) :
    ∃ f : ℝ → V,f b=x ∧ ∀ t∈Icc a b,HasDerivAt f (F (poleBoxProjection l h ord (f t))) t := by
  let clip:=poleBoxProjection l h ord
  obtain ⟨lc,inside,_⟩:=pole_box_projection_properties l h ord
  have comp : IsCompact (Icc l h):=isCompact_Icc
  obtain ⟨B,bound⟩:=comp.exists_bound_of_continuousOn (f:=F) (fun z hz=>(reg z hz).continuousAt.continuousWithinAt)
  obtain ⟨D,bd⟩:=comp.exists_bound_of_continuousOn (f:=fderiv ℝ F)
    (fun z hz=>((reg z hz).fderiv_right (m:=0) (by decide)).continuousAt.continuousWithinAt)
  let L : ℝ≥0:=⟨max D 0,le_max_right ..⟩
  let C : ℝ≥0:=⟨max B 0,le_max_right ..⟩
  have lip : LipschitzOnWith L F (Icc l h):= (convex_Icc l h).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz=>(reg z hz).differentiableAt le_rfl) (fun z hz=>(bd z hz).trans (le_max_left ..))
  have globalLip : LipschitzWith L (F ∘ clip) := LipschitzWith.of_dist_le_mul fun z y=>
    (lip.dist_le_mul _ (inside z) _ (inside y)).trans (mul_le_mul_of_nonneg_left (by simpa using lc.dist_le_mul z y) L.2)
  let R:=(C:ℝ)*max (b-(a-1)) (b+1-b)
  have data : IsPicardLindelof (fun _=>F ∘ clip) (a-1) b (b+1) x L R C :=
    ⟨⟨by linarith,by linarith⟩,mul_nonneg C.2 (le_trans (by linarith) (le_max_right _ _)),fun _ _=>globalLip.lipschitzOnWith,
     fun _ _=>continuousOn_const,fun _ _ z _=>(bound _ (inside z)).trans (le_max_left ..),by dsimp [R];rw [max_comm]⟩
  obtain ⟨f,base,path⟩:=data.exists_forall_hasDerivWithinAt_Icc_eq x
  refine ⟨f,base,fun t ht=>?_⟩
  have tlo : a-1<t:=by linarith [ht.1]
  have thi : t<b+1:=by linarith [ht.2]
  exact (path t ⟨tlo.le,thi.le⟩).hasDerivAt (Icc_mem_nhds tlo thi)

/-- On a finite inward interval, bounds for the angular and height
velocities confine the actual trajectory to precisely the box they predict. -/
theorem pole_finite_radius_box (F : V → V) (a b θ z A B : ℝ) (ab : a≤b) (pA : 0≤A) (pB : 0≤B)
    (l h : V) (lo : l=![a,θ-A*(b-a),z-B*(b-a)]) (hi : h=![b,θ+A*(b-a),z+B*(b-a)])
    (field : ∀ x∈Icc l h,ContDiffAt ℝ 1 F x ∧ F x 0=1 ∧ |F x 1|≤A ∧ |F x 2|≤B) :
    ∃ f : ℝ → V,f b=![b,θ,z] ∧ ∀ t∈Icc a b,f t∈Icc l h ∧ f t 0=t ∧
      |f t 1-θ|≤A*(b-t) ∧ |f t 2-z|≤B*(b-t) ∧ HasDerivAt f (F (f t)) t := by
  have width:=sub_nonneg.mpr ab
  have ord : l≤h := by
    rw [lo,hi];intro k;fin_cases k <;> simp <;> nlinarith [mul_nonneg pA width,mul_nonneg pB width]
  obtain ⟨_,inside,fixed⟩:=pole_box_projection_properties l h ord
  obtain ⟨f,base,ode⟩:=pole_clipped_interval_flow F l h ord (fun x hx=>(field x hx).1) ![b,θ,z] a b ab
  let v (t : ℝ):=F (poleBoxProjection l h ord (f t))
  have dv (k : Fin 3) (t) (ht : t∈Icc a b) : HasDerivAt (fun s=>f s k) (v t k) t :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (ode t ht))
  have prop (t) := (field _ (inside (f t))).2
  have endpt : b∈Icc a b:=⟨ab,le_rfl⟩
  refine ⟨f,base,fun t ht=>?_⟩
  have drift (k : Fin 3) (C : ℝ) (bd : ∀ t,|v t k|≤C) : |f t k-f b k|≤C*(b-t) := by
    have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs=>(dv k s hs).hasDerivWithinAt)
      (fun s _=>by simpa only [Real.norm_eq_abs] using bd s) (convex_Icc a b) endpt ht
    simpa only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub] using h
  have d0:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs=>((dv 0 s hs).sub (hasDerivAt_id s)).hasDerivWithinAt)
    (fun s _=>show ‖v s 0-1‖≤(0:ℝ) by rw [show v s 0=1 from (prop s).1];simp) (convex_Icc a b) endpt ht
  have rr : f t 0=t := by simpa [base,sub_eq_zero] using d0
  have d1 : |f t 1-θ|≤A*(b-t) := by simpa [base] using drift 1 A (fun s=>(prop s).2.1)
  have d2 : |f t 2-z|≤B*(b-t) := by simpa [base] using drift 2 B (fun s=>(prop s).2.2)
  have mem : f t∈Icc l h := by
    have da:=(abs_le.mp (d1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) pA)))
    have dz:=(abs_le.mp (d2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) pB)))
    rw [lo,hi];constructor <;> intro k <;> fin_cases k <;> simp <;> linarith [ht.1,ht.2,da.1,da.2,dz.1,dz.2]
  exact ⟨mem,rr,d1,d2,by simpa only [fixed _ mem] using ode t ht⟩
end
end Ericksen.Plane.Dilation
