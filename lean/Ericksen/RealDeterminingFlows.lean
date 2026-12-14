import Ericksen.NonremovablePoleAlignment
import Ericksen.InvariantPolynomialClosure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Frame Compatibility Matrix MvPolynomial
open scoped ContDiff

/-- The real word ideal is invariant under all three determining derivations before taking its radical. -/
theorem realWordIdeal_stable (d : V) (i : Fin 3) {p : Poly 17} (hp : p∈realWordIdeal d) :
    act (circuit d (geometricRhs d)) i p∈realWordIdeal d := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q,hq,w,rfl⟩:=h
    exact Ideal.subset_span ⟨q,hq,i::w,rfl⟩
  | zero => simp
  | add p q _ _ a b => simpa only [map_add] using (realWordIdeal d).add_mem a b
  | smul c p hp h =>
    change act _ i (c*p)∈_
    rw [Derivation.leibniz]
    exact (realWordIdeal d).add_mem ((realWordIdeal d).mul_mem_left _ h) ((realWordIdeal d).mul_mem_right _ hp)

/-- One finite list defines the whole real compatibility locus. The three derivative
matrices use that same list, independent of the state, the path and its controls. -/
theorem real_generator_matrices (d : V) :
    ∃ (n : ℕ) (g : Fin n → Poly 17) (A : Fin 3 → Fin n → Fin n → Poly 17),
      (∀ s,s∈realStates d ↔ ∀ j,eval s (g j)=0) ∧
      ∀ i j, act (circuit d (geometricRhs d)) i (g j)=∑ l,A i j l*g l := by
  classical
  obtain ⟨n,g,gen⟩:=Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp inferInstance (realWordIdeal d))
  change Ideal.span (range g)=realWordIdeal d at gen
  have dg (i : Fin 3) (j : Fin n) : act (circuit d (geometricRhs d)) i (g j)∈Ideal.span (range g) := by
    rw [gen];apply realWordIdeal_stable;rw [←gen];exact Ideal.subset_span ⟨j,rfl⟩
  choose A hA using fun i j=> Ideal.mem_span_range_iff_exists_fun.mp (dg i j)
  refine ⟨n,g,A,?_,fun i j=>(hA i j).symm⟩
  intro s
  rw [real_state_word_ideal,←gen,Ideal.span_le]
  exact ⟨fun h j=>h ⟨j,rfl⟩,fun h _ ⟨j,hj⟩=>hj ▸ h j⟩

/-- Differential of a polynomial evaluated on an ambient determining field, without
a state-space regularity assumption or membership in the zero set. -/
theorem determining_polynomial_differential (d : V) (i : Fin 3) (s : Vec 17) (p : Poly 17) :
    DifferentiableAt ℝ (fun x=>eval x p) s ∧
    fderiv ℝ (fun x=>eval x p) s (determining d i s)=eval s (act (circuit d (geometricRhs d)) i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [act,derivation_C]
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,by rw [fderiv_add hp.1 hq.1,ContinuousLinearMap.add_apply,hp.2,hq.2]⟩
  | mul_X p j hp =>
    let L : Vec 17 →L[ℝ] ℝ:=ContinuousLinearMap.proj j
    simp only [map_mul,eval_X,Derivation.leibniz,smul_eq_mul,map_add,act,mkDerivation_X]
    refine ⟨hp.1.mul L.differentiableAt,?_⟩
    have h:=(hp.1.hasFDerivAt.mul L.hasFDerivAt).fderiv
    change fderiv ℝ (fun x=>eval x p*L x) s _=_
    rw [h,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hp.2]
    rfl

/-- Real compatibility is preserved by any time-dependent continuous linear
combination of the three fields on a closed forward interval, even through a singular state. -/
theorem controlled_real_state_transport (d : V) (s : ℝ → Vec 17) (u : ℝ → V) {a b : ℝ} (ab : a≤b)
    (control : ContinuousOn u (Icc a b))
    (vel : ∀ t∈Icc a b,HasDerivAt s (∑ i,u t i • determining d i (s t)) t)
    (initial : s a∈realStates d) : s b∈realStates d := by
  obtain ⟨n,g,A,locus,system⟩:=real_generator_matrices d
  let y:=fun t j=>eval (s t) (g j)
  let c:=fun t j l=>∑ i,u t i*eval (s t) (A i j l)
  have cs : ContinuousOn s (Icc a b):=fun t ht=>(vel t ht).continuousAt.continuousWithinAt
  have coeff (j l) : ContinuousOn (fun t=>c t j l) (Icc a b):=
    continuousOn_finset_sum _ fun i _=>((continuous_apply i).comp_continuousOn control).mul
      ((A i j l).continuous_eval.comp_continuousOn cs)
  have ode (t) (ht : t∈Icc a b) : HasDerivAt y (fun j=>∑ l,c t j l*y t l) t := by
    apply hasDerivAt_pi.mpr;intro j
    have diff:=determining_polynomial_differential d 0 (s t) (g j)
    have eq:=diff.1.hasFDerivAt.comp_hasDerivAt t (vel t ht)
    convert eq using 1
    simp only [map_sum,map_smul,smul_eq_mul,fun i=> (determining_polynomial_differential d i (s t) (g j)).2,system,map_mul,c,y,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have zero:=zero_linear_system y c a b ab coeff ode (funext fun j=>(locus _).mp initial j)
  exact (locus _).mpr fun j=>congrFun zero j

/-- The same preservation statement holds in either time direction on the unordered
closed interval between the initial and final marks. -/
theorem controlled_real_state_transport_uIcc (d : V) (s : ℝ → Vec 17) (u : ℝ → V) {a b : ℝ}
    (control : ContinuousOn u (uIcc a b))
    (vel : ∀ t∈uIcc a b,HasDerivAt s (∑ i,u t i • determining d i (s t)) t)
    (initial : s a∈realStates d) : s b∈realStates d := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at control vel;exact controlled_real_state_transport d s u h control vel initial
  rw [uIcc_of_ge h] at control vel
  let rev:=fun t : ℝ=>a+b-t
  have maps : MapsTo rev (Icc b a) (Icc b a):=by intro t ht;constructor <;> dsimp [rev] <;> linarith [ht.1,ht.2]
  have rreg (t) : HasDerivAt rev (-1) t:=by simpa [rev] using (hasDerivAt_id t).const_sub (a+b)
  have law (t) (ht : t∈Icc b a) : HasDerivAt (s ∘ rev) (∑ i,(-u (rev t) i) • determining d i ((s ∘ rev) t)) t := by
    simpa [Function.comp_def,Finset.sum_neg_distrib] using (vel _ (maps ht)).scomp t (rreg t)
  have ret:=controlled_real_state_transport d (s ∘ rev) (fun t=> -u (rev t)) h
    (control.comp (by fun_prop) maps).neg law (by simpa [rev] using initial)
  simpa [rev] using ret

end
end Ericksen.Plane.Dilation
