import Ericksen.SingularRulerIntegration
import Ericksen.FrameProjector
import Ericksen.PressureContinuation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix Compatibility
open scoped ContDiff

private def spatialColumn (j : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def forceSlot (a : Fin 2) (j : Fin 3) : RulerData →L[ℝ] ℝ :=
  (force (fun k=>(ContinuousLinearMap.proj k : Vec 9 →L[ℝ] ℝ)) a j).comp
    (bracketProjection.comp (ContinuousLinearMap.fst ℝ _ _))

private lemma forceSlot_value (a : Fin 2) (j : Fin 3) (X : RulerData) :
    forceSlot a j X=force (brackets X.1) a j := by
  fin_cases a <;> fin_cases j <;> simp [forceSlot,force,brackets,bracketProjection]

/-- The six independent curl rows imply the force work identity for any ordered
pair, including equal and reversed directions, at the unintegrated state. -/
theorem formal_force_work (d : V) (sp : Spectrum d) (s : Vec 17) (a : Fin 2) (i j : Fin 3) :
    force (brackets (determining d i s)) a j-force (brackets (determining d j s)) a i=
      ∑ m,Frame.coeff (brackets s) i j m*force (brackets s) a m := by
  let L:=fun i j=>force (brackets (determining d i s)) a j-force (brackets (determining d j s)) a i-
    ∑ m,Frame.coeff (brackets s) i j m*force (brackets s) a m
  have skew (i j) : L i j= -L j i:=by
    dsimp only [L];simp_rw [reading_coeff_skew (brackets s) j i,neg_mul,Finset.sum_neg_distrib];ring
  have atpair (p : Fin 3) : L (lo p) (hi p)=0:=by
    apply sub_eq_zero.mpr
    simpa only [algebraicBracketJet,unpack_idx,brackets] using algebraic_force_curls d sp s a p
  exact sub_eq_zero.mp (alternating_three_pairs L skew (atpair 0) (atpair 1) (atpair 2) i j)

/-- An analytic matrix stress gives an analytic Cartesian force one-form. -/
theorem analytic_stress_force {B : V → Mat} {z : V} (reg : ∀ i j,AnalyticAt ℝ (fun y=>B y i j) z) :
    AnalyticAt ℝ (forceForm B) z := by
  apply Finset.univ.analyticAt_sum;intro i _
  have term (j : Fin 3) : AnalyticAt ℝ (partialD j (fun y=>B y i j)) z:=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector j : V)).analyticAt _).comp (reg i j).fderiv
  exact (Finset.univ.analyticAt_sum fun j _=>term j).smul analyticAt_const

/-- The derivative of each reconstructed spatial column along a principal
direction is exactly its spatial Koszul connection. -/
theorem ruler_spatial_column_derivative {d : V} (unit : ∀ i,d i≠0) {T : V → RulerData} {x : V}
    (law : spatialLaw (cartesianRate d) T x) (gr : gram (T x).2.1 d) (i j : Fin 3) :
    fderiv ℝ (fun y=>(T y).2.1 j) x ((T x).2.1 i)=frameRate d (brackets (T x).1) (T x).2.1 i j := by
  have eq:=((spatialColumn j).hasFDerivAt.comp x (derivative_of_spatialLaw law)).fderiv
  change fderiv ℝ ((spatialColumn j) ∘ T) x _=_
  rw [eq,ContinuousLinearMap.comp_apply,cartesianDifferential_director d unit _ gr];rfl

/-- On a genuine analytic ruler solution with the spatial Gram constraint, the
divergence one-form of each of the first two spatial projectors has the formal force readings. -/
theorem ruler_projector_work {d : V} (unit : ∀ i,d i≠0) {T : V → RulerData} {x : V}
    (law : spatialLaw (cartesianRate d) T x) (gr : gram (T x).2.1 d) (a : Fin 2) (j : Fin 3) :
    forceForm (Frame.tensor (fun i y=>(T y).2.1 i) d a.castSucc) x ((T x).2.1 j)=force (brackets (T x).1) a j := by
  rw [forceForm_eval]
  have diff (j) : DifferentiableAt ℝ (fun y=>(T y).2.1 j) x:=(spatialColumn j).differentiableAt.comp x law.1
  apply projector_work _ d unit _ _ gr diff _ a j
  intro i j k
  let E:=fun (j : Fin 3) (y : V)=>(T y).2.1 j
  have proj:=((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp x (diff j).hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ) ∘ E j) x _=_
  rw [proj,ContinuousLinearMap.comp_apply,ruler_spatial_column_derivative unit law gr];rfl

/-- The moving-frame curl identity makes a differentiable one-form closed.
The argument tests both slots on a spanning orthogonal frame. -/
theorem closed_ruler_work {d : V} (sp : Spectrum d) (unit : ∀ i,d i≠0) {T : V → RulerData} {x : V}
    (law : spatialLaw (cartesianRate d) T x) (gr : gram (T x).2.1 d) (a : Fin 2)
    (B : V → V →L[ℝ] ℝ) (db : DifferentiableAt ℝ B x)
    (read : ∀ᶠ y in 𝓝 x,∀ j,B y ((T y).2.1 j)=force (brackets (T y).1) a j) :
    ∀ v w : V,fderiv ℝ B x v w=fderiv ℝ B x w v := by
  let E:=fun (i : Fin 3) (y : V)=>(T y).2.1 i
  let b:=brackets (T x).1
  have test (i j : Fin 3) : fderiv ℝ B x (E i x) (E j x)+B x (frameRate d b (T x).2.1 i j)=
      force (brackets (determining d i (T x).1)) a j := by
    have eq : (fun y=>B y (E j y)) =ᶠ[𝓝 x] (forceSlot a j) ∘ T:=read.mono fun y h=>(h j).trans (forceSlot_value a j (T y)).symm
    have der:=congrArg (fun L : V →L[ℝ] ℝ=>L (E i x)) eq.fderiv_eq
    have dj : DifferentiableAt ℝ (E j) x:=(spatialColumn j).differentiableAt.comp x law.1
    rw [fderiv_clm_apply db dj,
      ((forceSlot a j).hasFDerivAt.comp x (derivative_of_spatialLaw law)).fderiv] at der
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,E,
      ruler_spatial_column_derivative unit law gr,cartesianDifferential_director d unit _ gr,forceSlot_value] at der
    exact (add_comm ..).trans der
  have sym (i j : Fin 3) : fderiv ℝ B x (E i x) (E j x)=fderiv ℝ B x (E j x) (E i x) := by
    have h:=congrArg (B x) (frameRate_torsion d unit b (T x).2.1 i j)
    simp only [map_sub,map_sum,map_smul,smul_eq_mul,read.self_of_nhds] at h
    linarith only [h,test i j,test j i,formal_force_work d sp (T x).1 a i j]
  intro v w
  have V:=ruler_expansion d (T x).2.1 gr unit v
  have W:=ruler_expansion d (T x).2.1 gr unit w
  conv_lhs => rw [←V,←W]
  conv_rhs => rw [←W,←V]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  dsimp only [E] at sym
  rw [sym];ring

/-- Both projector forces have local pressure potentials at the reconstructed
mark. The only inputs are the analytic ruler law and its spatial Gram equations. -/
theorem ruler_projector_pressures {d : V} (sp : Spectrum d) (unit : ∀ i,d i≠0) {T : V → RulerData}
    (an : AnalyticAt ℝ T 0)
    (near : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x ∧ gram (T x).2.1 d) (a : Fin 2) :
    ∃ p,pressureBalances (Frame.tensor (fun i y=>(T y).2.1 i) d a.castSucc) p 0 := by
  let P:=Frame.tensor (fun i y=>(T y).2.1 i) d a.castSucc
  have read:=near.mono fun z h j=>ruler_projector_work unit h.1 h.2 a j
  obtain ⟨p,prim⟩:=pressure_of_closed_form (forceForm P) 0 (by
    filter_upwards [near,an.eventually_analyticAt,eventually_eventually_nhds.mpr read] with x h reg eq
    have col (i j : Fin 3):=((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt _).comp
      (((spatialColumn i).analyticAt _).comp reg)
    have forceReg:=analytic_stress_force (B:=P) (fun i j=>
      (by simp only [P,Frame.tensor,div_eq_mul_inv];exact (((col a.castSucc i).mul (col a.castSucc j)).mul analyticAt_const)))
    exact ⟨forceReg.contDiffAt,closed_ruler_work sp unit h.1 h.2 a _ forceReg.differentiableAt eq⟩)
  exact ⟨p,(pressure_iff_primitive _ _ _).mpr prim⟩

end
end Ericksen.Plane.Dilation
