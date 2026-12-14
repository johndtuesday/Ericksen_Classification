import Ericksen.MaterialRoundMarks

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility
open scoped unitInterval

/-- Cartesian coordinates of the orthogonal projection onto the circle plane. -/
def roundCoordinates (P : MaterialRoundPlane) (x : V) : ℂ :=
  ⟨dot (x-P.origin) P.u,dot (x-P.origin) P.v⟩

/-- Embedding followed by plane-coordinate measurement is the identity. -/
theorem round_coordinates_embed (P : MaterialRoundPlane) (z : ℂ) : roundCoordinates P (roundEmbed P z)=z := by
  have sub : roundEmbed P z-P.origin=z.re • P.u+z.im • P.v := by unfold roundEmbed; abel
  apply Complex.ext <;> simp only [roundCoordinates,sub]
  · simpa using round_plane_dot P z.re z.im 1 0
  · simpa using round_plane_dot P z.re z.im 0 1

/-- The image of the arclength parametrization is precisely the Euclidean
circle of radius R in the two-plane. -/
theorem round_range (P : MaterialRoundPlane) {R : ℝ} (pr : 0<R) :
    range (roundParam P R)=roundEmbed P '' sphere (0:ℂ) R := by
  ext x; constructor
  · rintro ⟨s,rfl⟩
    let z : ℂ := ⟨R*Real.cos (s/R),R*Real.sin (s/R)⟩
    refine ⟨z,?_,by simp [z,roundParam,meridianCircle,roundEmbed]⟩
    rw [mem_sphere,dist_zero_right]
    have h:=Complex.sq_norm z
    simp only [Complex.normSq_apply,z] at h
    nlinarith [norm_nonneg z,show (R*Real.cos (s/R))^2+(R*Real.sin (s/R))^2=R^2 by
      rw [mul_pow,mul_pow,←mul_add,add_comm,Real.sin_sq_add_cos_sq,mul_one]]
  · rintro ⟨z,hz,rfl⟩
    rw [mem_sphere,dist_zero_right] at hz
    obtain ⟨a,b⟩ := And.intro (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
    rw [hz] at a b
    exact ⟨z.arg*R,by simp [roundParam,meridianCircle,roundEmbed,mul_div_cancel_right₀ _ pr.ne',a,b]⟩

/-- A continuously moving round plane gives all sweep data: compact phase
coverage and a continuous radial retraction defined off the plane-normal
axis. Input conditions are just the two-frame geometry, band and curvature bound. -/
def materialRoundSweep (c : MaterialCircleBand) (P : I → MaterialRoundPlane) (R : ℝ) (pr : 0<R)
    (co : Continuous fun t=>(P t).origin) (cu : Continuous fun t=>(P t).u)
    (cv : Continuous fun t=>(P t).v)
    (nu : ∀ t,dot ((P t).origin-c.sourceCenter) (P t).u=0)
    (nv : ∀ t,dot ((P t).origin-c.sourceCenter) (P t).v=0)
    (band : ∀ t s,roundParam (P t) R s-c.sourceCenter∈c.band)
    (cap : 1/R≤c.accelerationBound) : MaterialLoopSweep c := by
  let L t := materialRoundLoop c (P t) R pr (nu t) (nv t) (band t) cap
  let per:=2*Real.pi*R
  have pp : 0<per := (L 0).positive
  let Q := fun z : I × V=>roundCoordinates (P z.1) z.2
  have cq : Continuous Q := by
    change Continuous (fun z : I × V=>Complex.equivRealProdCLM.symm
      (dot (z.2-(P z.1).origin) (P z.1).u,dot (z.2-(P z.1).origin) (P z.1).v))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    have cd : Continuous (fun z : I × V=>z.2-(P z.1).origin) := continuous_snd.sub (co.comp continuous_fst)
    have pair (e : I → V) (he : Continuous e) : Continuous (fun z : I × V=>dot (z.2-(P z.1).origin) (e z.1)) :=
      continuous_finset_sum _ (fun i _=>((continuous_apply i).comp cd).mul ((continuous_apply i).comp (he.comp continuous_fst)))
    exact (pair _ cu).prodMk (pair _ cv)
  let normalize (z : ℂ) := (R/‖z‖) • z
  let π (z : I × V) := roundEmbed (P z.1) (normalize (Q z))
  refine { loop := L, trace := fun z=>roundParam (P z.1) R (per*(z.2:ℝ))
           continuous_trace := ?_, covers := ?_, domain := {z | Q z≠0}, open_domain := isOpen_ne_fun cq continuous_const
           projection := π, continuous_projection := ?_, lands := ?_, fixes := ?_ }
  · have a : Continuous (fun z : I × I=>0+per*(z.2:ℝ)/R) :=
      continuous_const.add ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).div_const R)
    exact ((co.comp continuous_fst).add ((continuous_const.mul (Real.continuous_cos.comp a)).smul (cu.comp continuous_fst))).add
      ((continuous_const.mul (Real.continuous_sin.comp a)).smul (cv.comp continuous_fst))
  · intro t; apply le_antisymm
    · rintro _ ⟨a,rfl⟩;exact mem_range_self _
    · rintro _ ⟨s,rfl⟩
      obtain ⟨y,hy,eq⟩ := (L t).periodic.exists_mem_Ico₀ (L t).positive s
      exact ⟨⟨y/per,unitInterval.div_mem hy.1 pp.le hy.2.le⟩,by
        change roundParam _ _ (per*(y/per))=_; rw [show per*(y/per)=y by field_simp];exact eq.symm⟩
  · intro z hz
    have nonzero : ‖Q z‖≠0 := norm_ne_zero_iff.mpr hz
    have cn : ContinuousAt (fun x=>normalize (Q x)) z :=
      (continuousAt_const.div cq.continuousAt.norm nonzero).smul cq.continuousAt
    exact ((co.comp continuous_fst).continuousAt.add ((Complex.continuous_re.continuousAt.comp cn).smul
      (cu.comp continuous_fst).continuousAt) |>.add ((Complex.continuous_im.continuousAt.comp cn).smul
      (cv.comp continuous_fst).continuousAt)).continuousWithinAt
  · intro z hz
    change π z∈range (roundParam (P z.1) R);rw [round_range _ pr]
    refine ⟨normalize (Q z),?_,rfl⟩
    simp only [normalize,mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_nonneg pr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  · intro t x hx;change x∈range (roundParam _ R) at hx
    rw [round_range _ pr] at hx
    obtain ⟨z,hz,rfl⟩ := hx; rw [mem_sphere,dist_zero_right] at hz
    have q : Q (t,roundEmbed (P t) z)=z := round_coordinates_embed _ _
    exact ⟨by change Q (t,roundEmbed (P t) z)≠0; rw [q]; exact norm_ne_zero_iff.mp (hz.trans_ne pr.ne'),by
      change roundEmbed _ (normalize (Q _))=_;simp [q,normalize,hz,pr.ne']⟩

end
end Ericksen.Plane.Dilation
