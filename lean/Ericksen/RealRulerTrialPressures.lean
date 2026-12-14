import Ericksen.CanonicalRulerPlacement
import Ericksen.RealStatePressureForms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility Metric

/-- An affine combination of two differentiable stresses inherits the
corresponding linear combination of their two pressure potentials. -/
theorem two_projector_pressure {P Q : V → Mat} {p q : V → ℝ} {x : V}
    (hp : pressureBalances P p x) (hq : pressureBalances Q q x)
    (regular : ∀ᶠ y in 𝓝 x,∀ i j,DifferentiableAt ℝ (fun z=>P z i j) y ∧ DifferentiableAt ℝ (fun z=>Q z i j) y)
    (a b : ℝ) (C : Mat) : pressureBalances (fun y=>a • P y+b • Q y+C) (fun y=>a*p y+b*q y) x := by
  filter_upwards [hp,hq,regular] with y pp qq reg
  have dp:=(pp.1.hasFDerivAt.const_mul a).add (qq.1.hasFDerivAt.const_mul b)
  refine ⟨dp.differentiableAt,fun i=>?_⟩
  have div : divergence (fun y=>a • P y+b • Q y+C) y i=a*divergence P y i+b*divergence Q y i:=by
    simp only [divergence,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    have h:=((((reg i j).1.hasFDerivAt.const_mul a).add ((reg i j).2.hasFDerivAt.const_mul b)).add_const (C i j)).fderiv
    change fderiv ℝ (fun z=>a*P z i j+b*Q z i j+C i j) y _=_
    rw [h];simp
  rw [div,dp.fderiv,pp.2,qq.2];simp

/-- Every constant spectral stress is the affine span of the first two
projectors and the identity in the actual spatial Cartesian coordinates. -/
theorem spectral_projector_span (d : V) (pos : ∀ i,0<d i) (T : V → RulerData) (x : V)
    (orth : (stateAxes d (T x)).transpose*stateAxes d (T x)=1) (w : V) :
    BlockStress.conjugate (stateAxes d (T x)) (diagonal w)=
      (w 0-w 2) • Frame.tensor (fun i y=>(T y).2.1 i) d 0 x+
      (w 1-w 2) • Frame.tensor (fun i y=>(T y).2.1 i) d 1 x+w 2 • (1:Mat) := by
  let U:=stateAxes d (T x)
  have tensor (i a b : Fin 3) : Frame.tensor (fun i y=>(T y).2.1 i) d i x a b=U a i*U b i:=by
    change (T x).2.1 i a*(T x).2.1 i b/d i=((T x).2.1 i a/Real.sqrt (d i))*((T x).2.1 i b/Real.sqrt (d i))
    rw [div_mul_div_comm,←pow_two,Real.sq_sqrt (pos i).le]
  have eq : U*U.transpose=(1:Mat):=mul_eq_one_comm.mp orth
  ext a b
  change (U*diagonal w*U.transpose) a b=(w 0-w 2)*Frame.tensor _ d 0 x a b+(w 1-w 2)*Frame.tensor _ d 1 x a b+w 2*(1:Mat) a b
  rw [tensor,tensor,←eq,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Fin.sum_univ_three,transpose_apply];ring

/-- In the canonical physical rulers the two formal curl primitives supply
actual local pressures for the strain and its adjugate. -/
theorem real_ruler_trial_pressures (d : V) (pos : ∀ i,0<d i) (sp : Spectrum d)
    (T : V → RulerData) (an : AnalyticAt ℝ T 0)
    (fit : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x ∧ rotationRulerConstraints d (T x)) :
    ∃ p q,pressureBalances (Frame.stateStrain d ∘ T) p 0 ∧
      pressureBalances ((fun X=>(Frame.stateStrain d X).adjugate) ∘ T) q 0 := by
  let P:=Frame.tensor (fun i y=>(T y).2.1 i) d
  have near : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x ∧ gram (T x).2.1 d:=fit.mono fun x h=>⟨h.1,h.2.2.2.2.2.1⟩
  obtain ⟨p,hp⟩:=ruler_projector_pressures sp (fun i=>(pos i).ne') an near 0
  obtain ⟨q,hq⟩:=ruler_projector_pressures sp (fun i=>(pos i).ne') an near 1
  have reg : ∀ᶠ y in 𝓝 (0:V),∀ i j,DifferentiableAt ℝ (fun z=>P 0 z i j) y ∧ DifferentiableAt ℝ (fun z=>P 1 z i j) y:=by
    filter_upwards [an.eventually_analyticAt] with y hy i j
    have col (k a : Fin 3) : DifferentiableAt ℝ (fun z=>(T z).2.1 k a) y:=by fun_prop (disch:=exact hy.differentiableAt)
    have diff (k : Fin 3) : DifferentiableAt ℝ (fun z=>P k z i j) y:=by
      dsimp [P,Frame.tensor];simp only [div_eq_mul_inv];exact ((col k i).mul (col k j)).mul_const _
    exact ⟨diff 0,diff 1⟩
  have allw (w : V) : ∃ p,pressureBalances (fun x=>BlockStress.conjugate (stateAxes d (T x)) (diagonal w)) p 0 := by
    exact ⟨_,pressure_of_stress_germ (fit.mono fun x h=>spectral_projector_span d pos T x h.2.2.2.1 w)
      (two_projector_pressure (P:=P 0) (Q:=P 1) hp hq reg (w 0-w 2) (w 1-w 2) (w 2 • (1:Mat)))⟩
  let w : V:=fun i=>d (Local.Spectrum.nextIndex i)*d (Local.Spectrum.lastIndex i)
  have adj : (diagonal d).adjugate=diagonal w:=by
    rw [adjugate_fin_three];ext i j;fin_cases i <;> fin_cases j <;>
      simp +decide [diagonal_apply,w,Local.Spectrum.nextIndex,Local.Spectrum.lastIndex] <;> ring
  obtain ⟨u,hu⟩:=allw d
  obtain ⟨v,hv⟩:=allw w
  refine ⟨u,v,pressure_of_stress_germ (fit.mono (fun x h=>h.2.2.2.2.1)) hu,pressure_of_stress_germ ?_ hv⟩
  filter_upwards [fit] with x h
  change (Frame.stateStrain d (T x)).adjugate=_
  rw [h.2.2.2.2.1,BlockStress.adjugate_conj _ _ h.2.2.2.1,adj]

end
end Ericksen.Plane.Dilation
