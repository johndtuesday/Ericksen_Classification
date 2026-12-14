import Ericksen.RealDeterminingFlows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Frame Compatibility MvPolynomial CylinderModes Cartesian
open scoped ContDiff

/-- A genuine Cartesian ruler trajectory projects to the controlled determining
system with coefficients supplied by its own moving spatial frame. -/
theorem ruler_state_derivative {d : V} {G : ℝ → RulerData} {t : ℝ} {a : Fin 3}
    (ode : HasDerivAt G (cartesianRate d a (G t)) t) :
    HasDerivAt (fun r=>(G r).1) (∑ i,((G t).2.1 i a/d i) • determining d i (G t).1) t := by
  let L:=ContinuousLinearMap.fst ℝ (Vec 17) (RulerColumns × RulerColumns × V)
  have h:=L.hasFDerivAt.comp_hasDerivAt t ode
  simpa only [cartesianRate,map_sum,map_smul] using h

/-- Real compatibility is conserved on the entire time interval of a Cartesian
ruler trajectory. Positive or negative time and singular initial states are allowed. -/
theorem ruler_real_transport (d : V) (a : Fin 3) (G : ℝ → RulerData) {t u : ℝ}
    (ode : ∀ x∈uIcc t u,HasDerivAt G (cartesianRate d a (G x)) x)
    (initial : (G t).1∈realStates d) : (G u).1∈realStates d := by
  have ct : ContinuousOn G (uIcc t u):=fun x hx=>(ode x hx).continuousAt.continuousWithinAt
  apply controlled_real_state_transport_uIcc d _ (fun x i=>(G x).2.1 i a/d i) _ (fun x hx=>ruler_state_derivative (ode x hx)) initial
  apply continuousOn_pi.mpr;intro i
  exact (((continuous_apply a).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).comp_continuousOn ct).div_const _

/-- One jointly analytic local time-and-state map integrates each Cartesian field.
For every nearby compatible initial state the resulting arc remains real compatible,
with all word-ideal equations preserved on both sides of time zero. -/
theorem singular_ruler_arc (d : V) (i : Fin 3) (o : RulerData) :
    ∃ F : ℝ×RulerData → RulerData,AnalyticAt ℝ F (0,o) ∧
      ∀ᶠ X in 𝓝 o,F (0,X)=X ∧ ∀ᶠ t in 𝓝 (0:ℝ),
        HasDerivAt (fun r=>F (r,X)) (cartesianRate d i (F (t,X))) t ∧
        (X.1∈realStates d → (F (t,X)).1∈realStates d) := by
  obtain ⟨F,an,patch⟩:=analytic_axial_endpoint (cartesianArcLift d i) o
  refine ⟨F,an,?_⟩
  filter_upwards [patch] with X localPatch
  have smooth : ContDiffAt ℝ 1 (cartesianRate d i) X:=(cartesianRate_analytic d i X trivial).contDiffAt
  obtain ⟨G,base,e,pe,sol⟩:=exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt (0:ℝ) smooth
  have op : Ioo (0-e) (0+e)∈𝓝 (0:ℝ):=Ioo_mem_nhds (by linarith) (by linarith)
  have same:=localPatch G base (mem_of_superset op sol)
  refine ⟨same.self_of_nhds.trans base,?_⟩
  filter_upwards [op,same.eventuallyEq_nhds] with t ht eq
  have incl : uIcc 0 t⊆Ioo (0-e) (0+e):=ordConnected_Ioo.uIcc_subset (by constructor <;> linarith) ht
  have der:=(sol t ht).congr_of_eventuallyEq eq
  have val : F (t,X)=G t:=eq.self_of_nhds
  refine ⟨by rw [val];exact der,?_⟩
  intro start
  rw [val]
  exact ruler_real_transport d i G (fun s hs=>sol s (incl hs)) (base.symm ▸ start)

/-- Evaluating the bracket polynomial of Appendix G at a real state gives the
signed coefficient with exactly the nine-slot ordering of the original coframe. -/
theorem algebraic_bracket_read (s : Vec 17) (i j k : Fin 3) :
    eval s (bracketPoly i j k)=Frame.coeff (brackets s) i j k := by
  fin_cases i <;> fin_cases j <;> simp [bracketPoly,eval_rename,Frame.coeff,brackets,Function.comp_def]

/-- The three ambient determining fields close under Lie bracket at every real
compatible state, whether regular or singular, with the stored structure functions. -/
theorem real_determining_bracket {d : V} {s : Vec 17} (real : s∈realStates d) (i j : Fin 3) :
    fderiv ℝ (determining d j) s (determining d i s)-
      fderiv ℝ (determining d i) s (determining d j s)=∑ l,Frame.coeff (brackets s) i j l • determining d l s := by
  let F:=circuit d (geometricRhs d)
  funext k
  have mem : defect F bracketPoly i j k∈realWordIdeal d :=
    Ideal.subset_span ⟨_,Or.inr ⟨i,j,k,rfl⟩,[],rfl⟩
  have vanish : eval s (defect F bracketPoly i j k)=0 := (real_state_word_ideal d s).mp real mem
  have dir (i j : Fin 3) : (fderiv ℝ (determining d j) s (determining d i s)) k=eval s (act F i (F j k)) := by
    let L : Vec 17 →L[ℝ] ℝ:=ContinuousLinearMap.proj k
    have h:=(L.hasFDerivAt.comp s ((determining_smooth d j).differentiable (by simp) s).hasFDerivAt).fderiv
    have e:=congrArg (fun D : Vec 17 →L[ℝ] ℝ=>D (determining d i s)) h
    exact e.symm.trans (determining_polynomial_differential d i s (F j k)).2
  simp only [defect,map_sub,map_sum,map_mul,algebraic_bracket_read,sub_eq_zero] at vanish
  simp only [Pi.sub_apply,dir,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact vanish

end
end Ericksen.Plane.Dilation
