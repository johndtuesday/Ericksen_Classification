import Ericksen.MarkedPolarAngleGradient

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame

/-- Integrate an exponential bound on the radial derivative on one lifted ray.
The right side retains the exact difference of the squared radii. -/
theorem pole_radial_angle_increment {F : P → ℂ} {a K : ℝ}
    (reg : ∀ p : P,p 0<a → DifferentiableAt ℝ F p)
    (bd : ∀ p : P,p 0<a → ‖fderiv ℝ F p‖≤K*Real.exp (2*p 0))
    (θ : ℝ) {x y : ℝ} (xy : x≤y) (left : y<a) :
    ‖F ![y,θ]-F ![x,θ]‖≤K/2*(Real.exp (2*y)-Real.exp (2*x)) := by
  let v (t : ℝ) := fderiv ℝ F ![t,θ] (basisVector 0)
  have dv (t : ℝ) (ht : t<a) : HasDerivAt (fun r => F ![r,θ]-F ![x,θ]) (v t) t := by
    have path : HasDerivAt (fun s : ℝ => (![s,θ]:P)) (basisVector 0) t := by
      apply hasDerivAt_pi.mpr;intro j;fin_cases j
      · simpa [basisVector] using hasDerivAt_id t
      · simpa [basisVector] using hasDerivAt_const t θ
    exact (((reg _ ht).hasFDerivAt.comp_hasDerivAt t path).sub_const _)
  have comp (t : ℝ) : HasDerivAt (fun r => K/2*(Real.exp (2*r)-Real.exp (2*x))) (K*Real.exp (2*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul 2).exp.sub_const (Real.exp (2*x))).const_mul (K/2)) using 1; ring
  have one : ‖(basisVector 0 : P)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun j => by simp [basisVector];split <;> norm_num
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary (a:=x) (b:=y)
    (fun t ht => (dv t (ht.2.trans_lt left)).continuousAt.continuousWithinAt)
    (fun t ht => (dv t (ht.2.trans left)).hasDerivWithinAt) (by simp) comp _ (right_mem_Icc.mpr xy)
  intro t ht
  exact ((fderiv ℝ F ![t,θ]).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) one).trans (bd _ (ht.2.trans left)))

/-- Compare any two finite lifted angles at one radius without any angular
periodicity. The separation factor is their actual distance on the cover. -/
theorem pole_angular_arc_increment {F : P → ℂ} {a K : ℝ}
    (reg : ∀ p : P,p 0<a → DifferentiableAt ℝ F p)
    (bd : ∀ p : P,p 0<a → ‖fderiv ℝ F p‖≤K*Real.exp (2*p 0))
    {l : ℝ} (left : l<a) (x y : ℝ) :
    ‖F ![l,y]-F ![l,x]‖≤K*Real.exp (2*l)*|y-x| := by
  have one : ‖(basisVector 1 : P)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun j => by simp [basisVector];split <;> norm_num
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => F ![l,t]) (f':=fun t => fderiv ℝ F ![l,t] (basisVector 1)) _ _ (mem_univ x) (mem_univ y)
  · intro t _
    have path : HasDerivAt (fun s : ℝ => (![l,s]:P)) (basisVector 1) t := by
      apply hasDerivAt_pi.mpr;intro j;fin_cases j
      · simpa [basisVector] using hasDerivAt_const t l
      · simpa [basisVector] using hasDerivAt_id t
    exact ((reg _ left).hasFDerivAt.comp_hasDerivAt t path).hasDerivWithinAt
  · intro t _
    exact ((fderiv ℝ F ![l,t]).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) one).trans (bd _ left))

/-- A squared-radius gradient estimate and unit modulus give one unit limit for
the entire unwrapped plane. The uniform error is at most half the gradient
constant times the squared radius, independently of the lifted angular label. -/
theorem pole_integrated_angle_limit {F : P → ℂ} {a K : ℝ} (pK : 0≤K)
    (reg : ∀ p : P,p 0<a → DifferentiableAt ℝ F p)
    (bd : ∀ p : P,p 0<a → ‖fderiv ℝ F p‖≤K*Real.exp (2*p 0))
    (unit : ∀ p : P,p 0<a → ‖F p‖=1) :
    ∃ v : ℂ,‖v‖=1 ∧ ∀ p : P,p 0<a → ‖F p-v‖≤K/2*Real.exp (2*p 0) := by
  let l (n : ℕ) := a-1-(n:ℝ)
  have left (n) : l n<a := by dsimp [l];have : 0≤(n:ℝ) := Nat.cast_nonneg n;linarith
  have deep : Tendsto l atTop atBot := by
    apply tendsto_atBot.mpr;intro t
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (a-1-t)] with n hn
    dsimp [l];linarith
  have vanish := Real.tendsto_exp_atBot.comp (deep.const_mul_atBot (by norm_num : (0:ℝ)<2))
  let z (n : ℕ) := F ![l n,0]
  have cau : CauchySeq z := by
    apply cauchySeq_of_le_tendsto_0' (fun n => K/2*Real.exp (2*l n))
    · intro n m nm
      have lm : l m≤l n := by dsimp [l];exact sub_le_sub_left (Nat.cast_le.mpr nm) _
      have h:=pole_radial_angle_increment reg bd 0 lm (left n)
      rw [dist_eq_norm];exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity))
    · simpa using vanish.const_mul (K/2)
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete cau
  refine ⟨v,?_,?_⟩
  · exact tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr fun n => (unit _ (left n)).symm)
  · intro p hp
    have repr : (![p 0,p 1]:P)=p := by ext i;fin_cases i <;> rfl
    have lim := (tendsto_const_nhds (x:=F p)).sub hv
    have err := (vanish.const_mul K).mul_const |p 1|
    have upper : Tendsto (fun n => K/2*Real.exp (2*p 0)+K*Real.exp (2*l n)*|p 1|) atTop (𝓝 (K/2*Real.exp (2*p 0))) := by
      simpa using (tendsto_const_nhds (x:=K/2*Real.exp (2*p 0))).add err
    apply le_of_tendsto_of_tendsto lim.norm upper
    filter_upwards [deep.eventually_le_atBot (p 0)] with n hn
    have radial:=pole_radial_angle_increment reg bd (p 1) hn hp
    rw [repr] at radial
    have arc:=pole_angular_arc_increment reg bd (left n) 0 (p 1)
    simp only [sub_zero] at arc
    exact (show ‖F p-z n‖≤‖F p-F ![l n,p 1]‖+‖F ![l n,p 1]-z n‖ by simpa only [dist_eq_norm] using dist_triangle (F p) (F ![l n,p 1]) (z n)).trans (add_le_add
      (radial.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity))) arc)
/-- For one physical transverse line, a quantitative gradient bound at signed
unit height supplies the same unit angle at every height on that side. The
error is evaluated at the exact squared relative radius, for every lifted angle. -/
theorem pole_integrated_slab_limit {d c q U w S e i j a K} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (pole : e=0 ∨ e=Real.pi) (hj : j≠i) (est : PoleLogAngleEstimate g (Real.cos e) i)
    (pK : 0≤K) (rate : ∀ p : P,p 0<a → ‖fderiv ℝ (poleFixedAngle g (Real.cos e) j) p‖≤K*Real.exp (2*p 0)) :
    ∃ (b : ℝ) (v : ℂ),‖v‖=1 ∧ ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,p 0-Real.log |h|<b →
      ‖poleFixedAngle g h j p-v‖≤K/2*Real.exp (2*(p 0-Real.log |h|)) := by
  obtain ⟨a₀,_,_,angle⟩:=est
  let b:=min a₀ a
  obtain ⟨v,unit,bd⟩:=pole_integrated_angle_limit (F:=poleFixedAngle g (Real.cos e) j) (a:=b) pK
    (fun p hp => (angle p (hp.trans_le (min_le_left ..)) j hj).1.differentiableAt (by decide))
    (fun p hp => rate p (hp.trans_le (min_le_right ..))) (fun p hp => (angle p (hp.trans_le (min_le_left ..)) j hj).2.1)
  refine ⟨b,v,unit,?_⟩
  intro h side p left
  have height : Real.exp (-Real.log |h|)*h=Real.cos e := by
    rcases pole with rfl|rfl
    · simp only [Real.cos_zero,one_mul] at side ⊢
      rw [abs_of_pos side,Real.exp_neg,Real.exp_log side,inv_mul_cancel₀ side.ne']
    · simp only [Real.cos_pi,neg_one_mul] at side ⊢
      have nh : h<0 := neg_pos.mp side
      rw [abs_of_neg nh,Real.exp_neg,Real.exp_log side,inv_neg,neg_mul,inv_mul_cancel₀ nh.ne]
  let y:=p+poleLogShift w (-Real.log |h|)
  have radial : y 0=p 0-Real.log |h| := by rfl
  rw [pole_fixed_angle_translate g pos inj H j h (-Real.log |h|),height]
  simpa only [←radial] using bd y (radial ▸ left)

end
end Ericksen.Plane.Dilation
