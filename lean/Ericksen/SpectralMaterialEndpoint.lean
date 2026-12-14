import Ericksen.SingularSpeedSpectrum

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- For a failed Lipschitz arc the squared material radius at its
intrinsic endpoint is exactly one reciprocal squared stretch. Distinct
stretches determine a unique label. The physical spatial radius is one. -/
theorem first_missing_spectral_radius {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (cy : Y.field 0=0)
    (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (K : ℝ≥0) (lip : LipschitzWith K γ)
    (T : I) (pt : 0<T) (miss : ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e)
    (L : I → realizedSphereInverses d D Y) (ct : ContinuousOn L (Iio T))
    (reach : ∀ t<T,liftPrefix (inverseSphereProjection d D Y) a γ t (L t))
    (G : I → V) (cg : Continuous G) (readG : ∀ t<T,G t=materialReading (L t)) :
    ∃! i : Fin 3,dot (G T-q) (G T-q)=(d i)⁻¹ := by
  obtain ⟨ma,sp,away⟩:=first_missing_paired_axes pos inj D Y q cq cy a γ K lip T pt miss L ct reach G cg readG
  letI : NeBot (𝓝[<] T):=earlier_time_filter pt
  have earlier : ∀ᶠ t in 𝓝[<] T,t<T:=self_mem_nhdsWithin
  let f (t : I):=(L t).property.choose
  have rep (t) : realizesSphereInverse D Y (L t).val (f t):=(L t).property.choose_spec
  have lm : Tendsto (fun t=>(f t).chart.base.coords) (𝓝[<] T) (𝓝 (G T)):=
    (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (earlier.mono fun t ht=>readG t ht)
  have ls : Tendsto (fun t=>(f t).point) (𝓝[<] T) (𝓝 (γ T).val):=
    ((continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (earlier.mono fun t ht=>((rep t).1.trans (congrArg Subtype.val (lift_prefix_endpoint (p:=inverseSphereProjection d D Y) (reach t ht)))).symm)
  have vel (Z : Generator 1) : Continuous Z.field:=by
    change Continuous (fun x : V=>(1:ℝ) • x+Z.rotation x+Z.translation);fun_prop
  have mv : D.field (G T)=G T-q:=by rw [proper_centered_velocity D q _ cq,ma,add_zero]
  have sv : Y.field (γ T).val=(γ T).val:=by rw [proper_centered_velocity Y 0 _ cy,sub_zero,sp,add_zero]
  have cu:=(vel D).continuousAt.tendsto.comp lm
  have cv:=(vel Y).continuousAt.tendsto.comp ls
  rw [mv] at cu;rw [sv] at cv
  obtain ⟨w,pw,bound⟩:=missing_time_lipschitz_brackets pos inj
  have big:=divergence_of_escape_scale pw (remaining_length_limit K T)
    (earlier.mono fun t ht=>mul_nonneg K.coe_nonneg (sub_nonneg.mpr (show (t:ℝ)≤T from ht.le)))
    (earlier.mono fun t ht=>bound D Y a γ K lip T miss t _ ht.le (reach t ht) (f t) (rep t))
  obtain ⟨i,eq⟩:=singular_speed_spectrum pos inj f D Y (Eventually.of_forall fun t=>(rep t).2.2)
    big (sub_ne_zero.mpr away) cu cv
  rw [(γ T).property,one_div] at eq
  have radius : dot (G T-q) (G T-q)=(d i)⁻¹:=by rw [eq,inv_inv]
  exact ⟨i,radius,fun j hj=>inj (inv_injective (hj.symm.trans radius))⟩
end
end Ericksen.Plane.Dilation
