import Ericksen.FixedAxisGramJets
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

private theorem pair_regular {f g : V→V} {x : V} (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y=>dot (f y) (g y)) x:=DifferentiableAt.sum (u:=Finset.univ) fun i _=>(differentiableAt_pi.mp df i).mul (differentiableAt_pi.mp dg i)

/-- The second derivative of the constant sum of squared column lengths
is a positive sum of squares when all column accelerations vanish. -/
theorem axis_trace_squares {C : Fin 3→V→V} {x d : V} {l : ℝ} (sc : ∀ i,ContDiffAt ℝ 2 (C i) x)
    (energy : ∀ᶠ y in 𝓝 x,∑ i,dot (C i y) (C i y)=l)
    (null : ∀ i,axisJet d (axisJet d (C i)) x=0) : ∀ i,axisJet d (C i) x=0 := by
  let V₁:=fun i=>axisJet d (C i)
  have first : ∀ᶠ y in 𝓝 x,∑ i,dot (V₁ i y) (C i y)=0:=by
    filter_upwards [Filter.eventually_all.mpr (fun i=>(sc i).eventually (by decide)),energy.eventually_nhds] with y s eq
    have de:=DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show (fun z=>∑ i,dot (C i z) (C i z)) =ᶠ[𝓝 y] fun _=>l from eq)) d
    rw [fderiv_sum (fun i _=>pair_regular ((s i).differentiableAt (by decide)) ((s i).differentiableAt (by decide))),ContinuousLinearMap.sum_apply,fderiv_const] at de
    have h (i : Fin 3) : fderiv ℝ (fun z=>dot (C i z) (C i z)) y d=dot (V₁ i y) (C i y)+dot (V₁ i y) (C i y):=by
      rw [cone_pair_derivative ((s i).differentiableAt (by decide)) ((s i).differentiableAt (by decide))]
      exact congrArg (fun a=>dot (V₁ i y) (C i y)+a) (dotProduct_comm ..)
    change ∑ i,fderiv ℝ (fun z=>dot (C i z) (C i z)) y d=0 at de
    simp only [h,Finset.sum_add_distrib] at de;linarith only [de]
  have d1 i:=(axis_jet_regular (k:=1) (sc i) d).differentiableAt (by decide)
  have dd:=DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show (fun z=>∑ i,dot (V₁ i z) (C i z)) =ᶠ[𝓝 x] fun _=>0 from first)) d
  rw [fderiv_sum (fun i _=>pair_regular (d1 i) ((sc i).differentiableAt (by decide))),ContinuousLinearMap.sum_apply,fderiv_const] at dd
  have read (i : Fin 3) : fderiv ℝ (fun z=>dot (V₁ i z) (C i z)) x d=dot (V₁ i x) (V₁ i x):=by
    rw [cone_pair_derivative (d1 i) ((sc i).differentiableAt (by decide)),show fderiv ℝ (V₁ i) x d=0 from null i];simp [dot,V₁,axisJet]
  change ∑ i,fderiv ℝ (fun z=>dot (V₁ i z) (C i z)) x d=0 at dd
  simp only [read] at dd
  exact fun i=>dotProduct_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>Finset.sum_nonneg (fun a _=>mul_self_nonneg (V₁ j x a)))).mp dd i (Finset.mem_univ _))

/-- A Cartesian repeated direction is a common translation in the two
flat developments. Constant axial pairing eliminates axial acceleration;
constant total Gram trace then eliminates every mixed Hessian component. -/
theorem fixed_axis_translation {F : V→V} {x d : V} {m l : ℝ} (sf : ContDiffAt ℝ 3 F x)
    (sur : ∀ᶠ q in 𝓝 x,Function.Surjective (fderiv ℝ F q))
    (axis : ∀ᶠ q in 𝓝 x,(pullMetric F q).mulVec d=m • d)
    (trace : ∀ᶠ q in 𝓝 x,tr (pullMetric F q)=l) :
    ∀ᶠ q in 𝓝 x,axisJet d F q=axisJet d F x ∧ ∀ w : V,axisJet d (axisJet w F) q=0 := by
  let C:=fun i : Fin 3=>pd i F
  have line : ∀ᶠ q in 𝓝 x,axisJet d (axisJet d F) q=0:=by
    filter_upwards [sf.eventually (by decide),sur,axis.eventually_nhds] with q s a g
    exact axis_jet_geodesic (s.of_le (by decide)) a g
  have en : ∀ᶠ q in 𝓝 x,∑ i,dot (C i q) (C i q)=l:=by
    filter_upwards [sf.eventually (by decide),trace] with q s h
    exact (Finset.sum_congr rfl (fun i _=>metric_entry_eq (s.differentiableAt (by decide)) i i)).trans h
  have mixed : ∀ᶠ q in 𝓝 x,fderiv ℝ (axisJet d F) q=0:=by
    filter_upwards [sf.eventually (by decide),line.eventually_nhds,en.eventually_nhds] with q s zero e
    have s2:=s.of_le (by decide : (2:WithTop ℕ∞)≤3)
    have null (i : Fin 3) : axisJet d (axisJet d (C i)) q=0:=by
      have eq : axisJet d (C i) =ᶠ[𝓝 q] axisJet (basisVector i) (axisJet d F):=(s.eventually (by decide)).mono fun y sy=>axis_jet_commute (sy.of_le (by decide)) d (basisVector i)
      change fderiv ℝ (axisJet d (C i)) q d=0
      rw [eq.fderiv_eq,show fderiv ℝ (axisJet (basisVector i) (axisJet d F)) q d=_ from axis_jet_commute (axis_jet_regular (k:=2) s d) d (basisVector i)]
      exact (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show axisJet d (axisJet d F) =ᶠ[𝓝 q] fun _=>0 from zero)) _).trans (by simp)
    have squares:=axis_trace_squares (fun i=>normal_pd_regular (k:=2) s i) e null
    ext w i
    conv_lhs=>rw [←basis_sum w,map_sum]
    simp only [map_smul,show ∀ j : Fin 3,fderiv ℝ (axisJet d F) q (basisVector j)=0 from fun j=>(axis_jet_commute s2 _ _).trans (squares j),smul_zero,Finset.sum_const_zero]
    rfl
  have frozen:=ruling_zero_derivative_constant (f:=axisJet d F) (by
    filter_upwards [sf.eventually (by decide),mixed] with q s h
    exact h ▸ ((axis_jet_regular (k:=2) s d).differentiableAt (by decide)).hasFDerivAt)
  filter_upwards [frozen,mixed,sf.eventually (by decide)] with q h eq s
  exact ⟨h,fun w=>(axis_jet_commute (s.of_le (by decide)) _ _).trans (by simp [axisJet,eq,show (fun y=>fderiv ℝ F y d)=axisJet d F from rfl])⟩

end
end Ericksen.Repeated
