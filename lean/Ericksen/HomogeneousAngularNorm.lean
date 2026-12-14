import Ericksen.HomogeneousQuotientVolume

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local

/-- Unnormalized degree-two Legendre polynomial. -/
def angularQuadratic (x : ℝ) := 3*x^2-1

/-- Endpoint logarithm on the spherical angular interval. -/
def angularEndpointLog (x : ℝ) := Real.log (1+x)-Real.log (1-x)

/-- Second homogeneous solution in a normalization with Wronskian eight. -/
def angularLogMode (x : ℝ) := angularQuadratic x * angularEndpointLog x - 6*x

/-- A solution of the homogeneous angular equation and its weighted derivative. -/
def angularNormMode (f u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt f (u x/(1-x^2)) x ∧ HasDerivAt u (-6*f x) x

private def pFlux (x : ℝ) := (1-x^2)*(6*x)
private def qFlux (x : ℝ) := pFlux x*angularEndpointLog x+2*angularQuadratic x-6*(1-x^2)

private theorem angular_weight_pos {x : ℝ} (h : x∈Ioo (-1:ℝ) 1) : 0<1-x^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h.2) (show 0<1+x by linarith only [h.1])]

private theorem angular_polynomial_deriv (x : ℝ) :
    HasDerivAt angularQuadratic (6*x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul 3).sub_const 1 using 1
  simp; ring

private theorem angular_log_deriv {x : ℝ} (h : x∈Ioo (-1:ℝ) 1) :
    HasDerivAt angularEndpointLog (2/(1-x^2)) x := by
  have hp : 0<1+x := by linarith only [h.1]
  have hm := sub_pos.mpr h.2
  have dx := hasDerivAt_id' x
  convert ((Real.hasDerivAt_log hp.ne').comp x (dx.const_add 1)).sub
    ((Real.hasDerivAt_log hm.ne').comp x (dx.const_sub 1)) using 1
  dsimp
  field_simp [hp.ne',hm.ne',(angular_weight_pos h).ne']
  ring

private theorem polynomial_mode : angularNormMode angularQuadratic pFlux := by
  intro x hx
  have dx := hasDerivAt_id' x
  constructor
  · simpa [pFlux,(angular_weight_pos hx).ne'] using angular_polynomial_deriv x
  · convert ((dx.pow 2).const_sub 1).mul (dx.const_mul 6) using 1
    dsimp [angularQuadratic]; ring

private theorem logarithmic_mode : angularNormMode angularLogMode qFlux := by
  intro x hx
  obtain ⟨_,dp⟩ := polynomial_mode x hx
  have dx := hasDerivAt_id' x
  have w := angular_weight_pos hx
  have dP := angular_polynomial_deriv x
  have dl := angular_log_deriv hx
  constructor
  · convert (dP.mul dl).sub (dx.const_mul 6) using 1
    dsimp [qFlux,pFlux]; field_simp [w.ne']; ring
  · convert (((dp.mul dl).add (dP.const_mul 2)).sub (((dx.pow 2).const_sub 1).const_mul 6)) using 1
    dsimp [angularLogMode,pFlux,angularQuadratic]; field_simp [w.ne']; ring

/-- The weighted Wronskian is constant throughout the open interval.
This argument also holds at zeros of either solution. -/
theorem angular_wronskian_constant {f u g v : ℝ → ℝ}
    (F : angularNormMode f u) (G : angularNormMode g v) :
    ∃ a : ℝ, ∀ x ∈ Ioo (-1:ℝ) 1, f x*v x-g x*u x=a := by
  have zero (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
      HasDerivAt (fun t => f t*v t-g t*u t) 0 x := by
    obtain ⟨df,du⟩ := F x hx
    obtain ⟨dg,dv⟩ := G x hx
    convert (df.mul dv).sub (dg.mul du) using 1
    ring
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (zero x hx).differentiableAt.differentiableWithinAt) (fun x hx => (zero x hx).deriv)

/-- Every open-interval homogeneous solution is a global linear combination
of the polynomial mode and the logarithmic one, across both polynomial zeros. -/
theorem angular_norm_mode_expansion {f u : ℝ → ℝ} (mode : angularNormMode f u) :
    ∃ a b : ℝ, ∀ x ∈ Ioo (-1:ℝ) 1, f x=a*angularQuadratic x+b*angularLogMode x := by
  obtain ⟨a,A⟩ := angular_wronskian_constant mode logarithmic_mode
  obtain ⟨b,B⟩ := angular_wronskian_constant polynomial_mode mode
  refine ⟨a/8,b/8,fun x hx => ?_⟩
  have det : angularQuadratic x*qFlux x-angularLogMode x*pFlux x=8 := by
    dsimp [angularQuadratic,qFlux,angularLogMode,pFlux]; ring
  linear_combination (angularQuadratic x/8)*(A x hx) + (angularLogMode x/8)*(B x hx) - (f x/8)*det

/-- The singular Legendre mode diverges at the north pole. -/
theorem angular_log_mode_at_pole : Tendsto angularLogMode (𝓝[<] (1:ℝ)) atTop := by
  have ix : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have one : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    have m : MapsTo (fun x : ℝ => 1-x) (Iio 1) (Ioi 0) := by
      intro x hx
      change 0<1-x
      exact sub_pos.mpr hx
    simpa using (continuous_sub_left (1:ℝ)).continuousWithinAt.tendsto_nhdsWithin (x:=1) m
  have lo := Real.tendsto_log_nhdsGT_zero.comp one
  have hi := ((Real.continuousAt_log (by norm_num : (1:ℝ)+1≠0)).tendsto).comp
    (tendsto_const_nhds.add ix)
  have logtop : Tendsto angularEndpointLog (𝓝[<] (1:ℝ)) atTop := by
    simpa only [angularEndpointLog,sub_eq_add_neg,Function.comp_def] using hi.add_atTop (tendsto_neg_atTop_iff.mpr lo)
  have P : Tendsto angularQuadratic (𝓝[<] (1:ℝ)) (𝓝 (3*1^2-1)) :=
    (tendsto_const_nhds.mul (ix.pow 2)).sub tendsto_const_nhds
  simpa only [angularLogMode,sub_eq_add_neg] using
    (P.pos_mul_atTop (by norm_num) logtop).atTop_add ((tendsto_const_nhds (x:=(6:ℝ))).mul ix).neg

/-- Uniform boundedness removes the endpoint-logarithmic mode. The
interior pressure equation then forces the angular norm to be quadratic.
No endpoint derivative or boundary value of N is assumed. -/
theorem bounded_homogeneous_angular_norm (N : ℝ → ℝ) (c : ℝ)
    (reg : ContDiffOn ℝ 2 N (Ioo (-1:ℝ) 1))
    (equation : ∀ x ∈ Ioo (-1:ℝ) 1,HasDerivAt (fun t => (1-t^2)*deriv N t) (c-6*N x) x)
    (bound : ∃ B : ℝ,∀ x ∈ Ioo (-1:ℝ) 1, |N x|≤B) (positive : 0<N 0) :
    ∃ α γ : ℝ, 0<α ∧ ∀ x ∈ Ioo (-1:ℝ) 1,N x=α+γ*x^2 := by
  let F := fun x => N x-c/6
  let U := fun x => (1-x^2)*deriv N x
  have mode : angularNormMode F U := by
    intro x hx
    have dn := (reg.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by decide)
    constructor
    · simpa [U,F,(angular_weight_pos hx).ne'] using dn.hasDerivAt.sub_const (c/6)
    · convert equation x hx using 1; dsimp [F]; ring
  obtain ⟨a,b,rep⟩ := angular_norm_mode_expansion mode
  obtain ⟨B,bounded⟩ := bound
  have ix : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have P : Tendsto angularQuadratic (𝓝[<] (1:ℝ)) (𝓝 (3*1^2-1)) :=
    (tendsto_const_nhds.mul (ix.pow 2)).sub tendsto_const_nhds
  have hood : Ioo (-1:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have bz : b=0 := by
    rcases lt_trichotomy b 0 with neg|eq|pos
    · have inf := ((tendsto_const_nhds (x := -a)).mul P).add_atTop (angular_log_mode_at_pole.const_mul_atTop (neg_pos.mpr neg))
      obtain ⟨x,hx,h⟩ := ( (show ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (-1:ℝ) 1 from hood).and
        (inf.eventually_gt_atTop (B+c/6))).exists
      have low := (abs_le.mp (bounded x hx)).1
      have repx := rep x hx
      dsimp [F] at h repx
      linarith only [low,repx,h]
    · exact eq
    · have inf := ((tendsto_const_nhds (x := a)).mul P).add_atTop (angular_log_mode_at_pole.const_mul_atTop pos)
      obtain ⟨x,hx,h⟩ := ( (show ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (-1:ℝ) 1 from hood).and
        (inf.eventually_gt_atTop (B-c/6))).exists
      have high := (abs_le.mp (bounded x hx)).2
      have repx := rep x hx
      dsimp [F] at h repx
      linarith only [high,repx,h]
  have zero := rep 0 (by constructor <;> norm_num)
  simp [F,angularQuadratic,bz] at zero
  refine ⟨N 0,3*a,positive,fun x hx => ?_⟩
  have rel := rep x hx
  simp only [F,angularQuadratic,bz,zero_mul,add_zero] at rel
  linarith only [rel,zero]

/-- Joint angular norm and volume reduction with the two actual boundary
readings. The given norm has no prescribed pole values or derivatives.
Its interior upper and positive lower bounds suffice. -/
theorem bounded_angular_quotient_rigidity (N y : ℝ → ℝ) (c κ : ℝ) (hk : 0<κ)
    (reg : ContDiffOn ℝ 2 N (Ioo (-1:ℝ) 1))
    (equation : ∀ x ∈ Ioo (-1:ℝ) 1,HasDerivAt (fun t => (1-t^2)*deriv N t) (c-6*N x) x)
    (bounds : ∃ m B : ℝ,0<m ∧ ∀ x ∈ Ioo (-1:ℝ) 1,m≤N x ∧ |N x|≤B)
    (ct : ContinuousOn y (Icc (-1) 1))
    (volume : ∀ x ∈ Ioo (-1:ℝ) 1,HasDerivAt y (1/(κ*(Real.sqrt (N x))^3)) x)
    (south : y (-1)= -1) (north : y 1=1) :
    ∃ α γ : ℝ, 0<α ∧ (∀ x ∈ Ioo (-1:ℝ) 1,N x=α+γ*x^2) ∧
      (∀ x ∈ Icc (-1:ℝ) 1,y x=x/(κ*α*Real.sqrt (α+γ*x^2))) ∧ (κ*α)^2*(α+γ)=1 := by
  obtain ⟨m,B,hm,b⟩ := bounds
  have base : (0:ℝ)∈Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨α,γ,ha,profile⟩ := bounded_homogeneous_angular_norm N c reg equation
    ⟨B,fun x hx => (b x hx).2⟩ (lt_of_lt_of_le hm (b 0 base).1)
  have cl : IsClosed {x : ℝ | m≤α+γ*x^2} := isClosed_le continuous_const (by fun_prop)
  have incl : Ioo (-1:ℝ) 1 ⊆ {x : ℝ | m≤α+γ*x^2} := by
    intro x hx
    change m≤α+γ*x^2
    rw [←profile x hx]
    exact (b x hx).1
  have lower := closure_minimal incl cl
  rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at lower
  refine ⟨α,γ,ha,profile,homogeneous_quotient_volume α γ κ y ha hk (fun x hx => lt_of_lt_of_le hm (lower hx))
    ct (fun x hx => ?_) south north⟩
  simpa only [←profile x hx] using volume x hx

/-- Both explicit degree-two Legendre solutions have global weighted
fluxes on the open arc. Their weighted Wronskian is eight everywhere. -/
theorem angular_fundamental_fluxes :
    ∃ U V : ℝ → ℝ,angularNormMode angularQuadratic U ∧ angularNormMode angularLogMode V ∧
      ∀ x : ℝ,angularQuadratic x*V x-angularLogMode x*U x=8 := by
  exact ⟨pFlux,qFlux,polynomial_mode,logarithmic_mode,fun x => by
    dsimp [angularQuadratic,qFlux,angularLogMode,pFlux]; ring⟩

end
end Ericksen.Plane
