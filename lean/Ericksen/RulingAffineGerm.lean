import Ericksen.RulingBendRiccati
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Zero Fréchet derivative on an open germ gives the marked constant
on a smaller Euclidean ball, for scalar or vector-valued readings. -/
theorem ruling_zero_derivative_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V→E} {x : V} (h : ∀ᶠ y in 𝓝 x,HasFDerivAt f (0 : V→L[ℝ]E) y) : ∀ᶠ y in 𝓝 x,f y=f x := by
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (fun z hz=>(ball hz).differentiableAt.differentiableWithinAt) (fun {z} hz=>(ball hz).fderiv) hy (Metric.mem_ball_self hr)

/-- A nonzero vector reading whose derivative is a scalar multiple of
itself is a positive scalar multiple of its marked value throughout a germ.
Only a linear measurement equal to one at the mark is used as denominator. -/
theorem ruling_homogeneous_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : V→E} {x : V} (ell : E→L[ℝ]ℝ) (mark : ell (Z x)=1)
    (law : ∀ᶠ q in 𝓝 x,DifferentiableAt ℝ Z q ∧ ∀ w : V,∃ c : ℝ,fderiv ℝ Z q w=c • Z q) :
    ∀ᶠ q in 𝓝 x,0<ell (Z q) ∧ Z q=ell (Z q) • Z x := by
  let g:=ell ∘ Z
  let f (q : V):=(g q)⁻¹ • Z q
  have pos : ∀ᶠ q in 𝓝 x,0<g q:=continuousAt_const.eventually_lt (ell.continuous.continuousAt.comp law.self_of_nhds.1.continuousAt) (by change (0:ℝ)<ell (Z x);rw [mark];norm_num)
  have const:=ruling_zero_derivative_constant (f:=f) (by
    filter_upwards [law,pos] with q h p
    have dg:=ell.hasFDerivAt.comp q h.1.hasFDerivAt
    have df:=((hasDerivAt_inv p.ne').comp_hasFDerivAt q dg).smul h.1.hasFDerivAt
    have zero : fderiv ℝ f q=0:=by
      ext w
      obtain ⟨c,hc⟩:=h.2 w
      rw [show fderiv ℝ f q=_ from df.fderiv]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.zero_apply,Function.comp_apply,ContinuousLinearMap.neg_apply,hc,map_smul,smul_eq_mul,smul_smul]
      change ((g q)⁻¹*c) • Z q+(_ • Z q)=0
      rw [←add_smul]
      apply (show ∀ t : ℝ,t=0 → t • Z q=0 from fun _ ht=>by rw [ht,zero_smul])
      change (g q)⁻¹*c+_ =0; change (g q)⁻¹*c+(-(g q ^ 2)⁻¹)*(c*g q)=0
      field_simp [p.ne'];ring
    exact zero ▸ (show DifferentiableAt ℝ f q from df.differentiableAt).hasFDerivAt)
  filter_upwards [pos,const] with q p h
  change (g q)⁻¹ • Z q=(g x)⁻¹ • Z x at h
  rw [show g x=1 from mark,inv_one,one_smul] at h
  exact ⟨p,by change Z q=g q • Z x;rw [←h,smul_smul,mul_inv_cancel₀ p.ne',one_smul]⟩

/-- The ruling and its bend determine a positive scale shared by the
affine intercept and slope. This includes a zero bend at the marked point. -/
theorem ruling_affine_germ {D : V→V} {b : V→ℝ} {x : V} (sd : ContDiffAt ℝ 2 D x) (sb : ContDiffAt ℝ 1 b x)
    (law : ∀ᶠ q in 𝓝 x,dot (D q) (D q)=1 ∧ ∀ w : V,fderiv ℝ D q w=b q • (w-dot w (D q) • D q)) :
    ∃ g : V→ℝ,∀ᶠ q in 𝓝 x,0<g q ∧ b q=g q*b x ∧ D q=g q • (D x+b x • (q-x)) := by
  let Z (q : V):=(D q-b q • (q-x),b q)
  let ell : (V×ℝ)→L[ℝ]ℝ:=(axisForm (D x)).comp (ContinuousLinearMap.fst ℝ V ℝ)
  have z0 : Z x=(D x,b x):=by simp [Z]
  have mark : ell (Z x)=1:=by rw [z0];exact (axisForm_apply ..).trans law.self_of_nhds.1
  have scale:=ruling_homogeneous_ratio (Z:=Z) ell mark (by
    filter_upwards [sd.eventually (by decide),sb.eventually (by decide),eventually_eventually_nhds.mpr law] with q rD rb near
    have dd:=rD.differentiableAt (by decide); have db:=rb.differentiableAt (by decide)
    have zero:=ruling_bend_riccati rD db near.self_of_nhds.1 (near.mono fun _ h=>h.2)
    have dz:=(dd.hasFDerivAt.sub (db.hasFDerivAt.smul ((hasFDerivAt_id q).sub_const x))).prodMk db.hasFDerivAt
    refine ⟨dz.differentiableAt,?_⟩
    intro w
    refine ⟨-b q*dot w (D q),?_⟩
    rw [show fderiv ℝ Z q=_ from dz.fderiv]
    apply Prod.ext
    · ext i
      change (fderiv ℝ D q w i-(b q*w i+fderiv ℝ b q w*(q i-x i)))=(-b q*dot w (D q))*(D q i-b q*(q i-x i))
      rw [near.self_of_nhds.2 w,zero]; simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring
    · change fderiv ℝ b q w= -b q*dot w (D q)*b q;rw [zero];ring)
  refine ⟨fun q=>ell (Z q),?_⟩
  filter_upwards [scale] with q h
  have eq:=h.2
  conv_rhs at eq => rw [z0]
  have t:=congrArg Prod.fst eq
  have slope : b q=ell (Z q)*b x:=congrArg Prod.snd eq
  refine ⟨h.1,slope,?_⟩
  change D q-b q • (q-x)=ell (Z q) • D x at t
  rw [sub_eq_iff_eq_add,slope,←smul_smul,←smul_add] at t
  exact t

end
end Ericksen.Repeated
