import Ericksen.ProperLeafCartesian

namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- A nonzero shape profile supplies a smaller open slope interval on which
the off-diagonal pivot is nonzero and the signed radicand is positive. -/
theorem proper_leaf_regular_interval {a z d : ℝ} {F : ℝ → ℝ} (signs : d^2=1)
    (reg : ∀ x∈Ioo a z, ContinuousAt F x) {x : ℝ} (hx : x∈Ioo a z) (live : F x≠0) :
    ∃ l u s : ℝ,l<u ∧ (s=1 ∨ s= -1) ∧ ∀ t∈Ioo l u,t∈Ioo a z ∧ -t*F t≠0 ∧ 0<s*(t^2+d) := by
  have near : ∀ᶠ t in 𝓝 x,t∈Ioo a z ∧ F t≠0 := Filter.Eventually.and (isOpen_Ioo.mem_nhds hx) ((reg x hx).eventually_ne live)
  obtain ⟨b,c,hx',sub⟩:=near.exists_Ioo_subset
  have inf := (Ioo_infinite (hx'.1.trans hx'.2)).diff (show ({0,1,-1} : Set ℝ).Finite by simp)
  obtain ⟨y,hy,avoid⟩:=inf.nonempty
  have h:=sub hy
  change y∈Ioo a z ∧ F y≠0 at h
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at avoid
  have rad : y^2+d≠0 := by
    rcases sq_eq_one_iff.mp signs with hp|hm
    · nlinarith [sq_nonneg y]
    · intro zero
      exact (sq_eq_one_iff.mp (show y^2=1 by linarith)).elim avoid.2.1 avoid.2.2
  obtain ⟨s,sg,ps⟩ : ∃ s : ℝ,(s=1 ∨ s= -1) ∧ 0<s*(y^2+d) := by
    rcases lt_or_gt_of_ne rad with neg|pos
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by linarith⟩
  have ct : Continuous (fun t : ℝ=>s*(t^2+d)) := by fun_prop
  have pn := ct.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ps)
  have pp : ∀ᶠ t in 𝓝 y,t∈Ioo a z ∧ -t*F t≠0 ∧ 0<s*(t^2+d) := by
    filter_upwards [isOpen_Ioo.mem_nhds h.1,continuousAt_id.eventually_ne avoid.1,
      (reg y h.1).eventually_ne h.2,pn] with t ht nt ft pt
    exact ⟨ht,mul_ne_zero (neg_ne_zero.mpr nt) ft,pt⟩
  obtain ⟨l,u,hy',incl⟩:=pp.exists_Ioo_subset
  exact ⟨l,u,s,hy'.1.trans hy'.2,sg,fun _ ht=>incl ht⟩

/-- The two leaf velocity entries, three shape entries, and three pencil
entries in a homogeneous Cartesian leaf chart at a fixed time. The curvature
is the measured Cartesian second variation, and the shape is nonsingular
at one slope. The signs and spectral readings are constant on the interval. -/
def properLeafChart (a z ex ez k σ δ : ℝ) (V W A C F P R U : ℝ → ℝ) : Prop :=
  ex^2=1 ∧ ez^2=1 ∧ 0<σ^2-4*δ ∧
  (∃ x∈Ioo a z,A x*F x-(C x)^2≠0) ∧
  (∀ x∈Ioo a z,∀ f∈({V,W,A,C,F} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x) ∧
  (∀ x∈Ioo a z,DifferentiableAt ℝ (deriv V) x) ∧
  (∀ x∈Ioo a z,∀ f∈({P,R,U} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
  (∀ x∈Ioo a z,properCartesianStrainRows ex ez k V W A C F x) ∧
  (∀ x∈Ioo a z,ex*P x+ez*U x=σ) ∧ (∀ x∈Ioo a z,ex*ez*(P x*U x-(R x)^2)=δ) ∧
  (∀ x∈Ioo a z,(ex*A x-ez*F x)*R x=C x*(ex*P x-ez*U x)) ∧
  ∀ x∈Ioo a z,properLeafCurvature P R U x=A x*F x-(C x)^2

/-- The homogeneous Cartesian leaf equations of §F.3.11 have no solution
with a nonsingular shape at even one slope. This derives the signed pivot
interval, shape potential readings, and gap from the input measurements. -/
theorem proper_homogeneous_leaf_impossible {a z ex ez k σ δ : ℝ} {V W A C F P R U : ℝ → ℝ}
    (chart : properLeafChart a z ex ez k σ δ V W A C F P R U) : False := by
  obtain ⟨sx,sz,distinct,⟨x,hx,mark⟩,reg,regV,smooth,rows,tr,det,comm,curv⟩:=chart
  obtain ⟨α,sh⟩:=proper_leaf_shape_and_balance sz reg regV (fun t ht=>(proper_leaf_cartesian_strain_iff (reg t ht)).mp (rows t ht))
  have shape (t) (ht : t∈Ioo a z) : A t*F t-(C t)^2=α*F t := by rw [(sh t ht).1,(sh t ht).2.1];ring
  rw [shape x hx] at mark
  obtain ⟨l,u,s,width,sign,patch⟩:=proper_leaf_regular_interval
    (d:=ex*ez) (by rw [mul_pow,sx,sz,one_mul]) (fun t ht=>(reg t ht F (by simp)).continuousAt) hx
    (right_ne_zero_of_mul mark)
  have sub (t) (ht : t∈Ioo l u) := (patch t ht).1
  apply proper_homogeneous_pencil_impossible (g:=fun t=>ez*W t) width sx sz sign
    (fun t ht=>(patch t ht).2.2) (left_ne_zero_of_mul mark) (fun t ht=>(patch t ht).2.1)
    (fun t ht=>⟨(sh t (sub t ht)).2.2.1,reg t (sub t ht) F (by simp)⟩)
    (fun t ht=>(sh t (sub t ht)).2.2.2) (fun t ht=>smooth t (sub t ht)) distinct
    (fun t ht=>tr t (sub t ht)) (fun t ht=>det t (sub t ht))
  · intro t ht
    simpa only [(sh t (sub t ht)).1,(sh t (sub t ht)).2.1] using comm t (sub t ht)
  · exact fun t ht=>(curv t (sub t ht)).trans (shape t (sub t ht))

end
end Ericksen.OneTwist
