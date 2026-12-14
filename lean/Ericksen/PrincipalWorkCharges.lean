import Ericksen.PrincipalSpinEnergy
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The three quadratic charges (S5), in manuscript order J₁,J₂,J₃. -/
def netWorkCharges (q : ℝ) (u : Vec 6) : V :=
  ![(1-q)*(u 2)^2+(u 4)^2,(u 0)^2-q/(1-q)*(u 5)^2,(u 1)^2+q*(u 3)^2]

/-- The differentials of the three charges on an arbitrary tangent
of the six-dimensional work space. -/
theorem net_work_charge_differential (q : ℝ) (u v : Vec 6) :
    fderiv ℝ (netWorkCharges q) u v =
      ![2*((1-q)*u 2*v 2+u 4*v 4),2*(u 0*v 0-q/(1-q)*u 5*v 5),2*(u 1*v 1+q*u 3*v 3)] := by
  have h (i : Fin 6) := (ContinuousLinearMap.proj i : Vec 6 →L[ℝ] ℝ).hasFDerivAt (x:=u)
  have sq (i : Fin 6) := (h i).mul (h i)
  let A : Fin 3 → Vec 6 →L[ℝ] ℝ :=
    ![((1-q) • ((2*u 2) • ContinuousLinearMap.proj 2)) + (2*u 4) • ContinuousLinearMap.proj 4,
      (2*u 0) • ContinuousLinearMap.proj 0 - (q/(1-q)) • ((2*u 5) • ContinuousLinearMap.proj 5),
      (2*u 1) • ContinuousLinearMap.proj 1 + q • ((2*u 3) • ContinuousLinearMap.proj 3)]
  have ds (i : Fin 6) : HasFDerivAt (fun x : Vec 6=>(x i)^2) ((2*u i) • (ContinuousLinearMap.proj i : Vec 6 →L[ℝ] ℝ)) u := by
    simpa [pow_two,two_mul,add_smul] using sq i
  have der : HasFDerivAt (netWorkCharges q) (ContinuousLinearMap.pi A) u := by
    apply hasFDerivAt_pi.mpr
    intro i;fin_cases i
    · exact ((ds 2).const_mul (1-q)).add (ds 4)
    · exact (ds 0).sub ((ds 5).const_mul (q/(1-q)))
    · exact (ds 1).add ((ds 3).const_mul q)
  rw [der.fderiv]
  ext i; fin_cases i <;> simp [A] <;> ring

/-- Both polynomial vector fields annihilate the differentials of all three
charges at every state, including states outside a physical solution. -/
theorem net_work_charges_conserved {q : ℝ} (hq : q≠0) (hj : 1-q≠0) (u : Vec 6) :
    fderiv ℝ (netWorkCharges q) u (netFirstWorkField q u)=0 ∧
    fderiv ℝ (netWorkCharges q) u (netSecondWorkField q u)=0 := by
  rw [net_work_charge_differential,net_work_charge_differential]
  constructor <;> ext i <;> fin_cases i <;>
    simp [netFirstWorkField,netSecondWorkField] <;> (try field_simp [hq,hj]) <;> ring

/-- On any differentiable orbit of either work field, the three charges
are constant on its interval of definition. -/
theorem net_work_charges_on_interval {q : ℝ} (hq : q≠0) (hj : 1-q≠0)
    {s : Set ℝ} (interval : Convex ℝ s) (U : ℝ → Vec 6)
    (flow : ∀ t∈s,HasDerivAt U (netFirstWorkField q (U t)) t ∨ HasDerivAt U (netSecondWorkField q (U t)) t)
    {a b : ℝ} (ha : a∈s) (hb : b∈s) : netWorkCharges q (U a)=netWorkCharges q (U b) := by
  have reg : Differentiable ℝ (netWorkCharges q) := by
    intro u;apply differentiableAt_pi.mpr;intro i;fin_cases i <;>
      dsimp [netWorkCharges] <;> fun_prop
  have deriv (t : ℝ) (ht : t∈s) : HasDerivAt (fun v=>netWorkCharges q (U v)) 0 t := by
    obtain ⟨h₁,h₂⟩:=net_work_charges_conserved hq hj (U t)
    rcases flow t ht with h|h
    · simpa only [h₁] using (reg (U t)).hasFDerivAt.comp_hasDerivAt t h
    · simpa only [h₂] using (reg (U t)).hasFDerivAt.comp_hasDerivAt t h
  have eq:=interval.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht=>(deriv t ht).hasDerivWithinAt)
    (fun _ _=>show ‖(0:V)‖≤(0:ℝ) by simp) hb ha
  simpa [sub_eq_zero] using eq

/-- Positive outer charges and a nonzero middle charge exclude every
incoming fork on that charge level. The hypothesis refers to the
three charges of this very state. -/
theorem net_nonzero_charges_exclude_forks (q : ℝ) (u : Vec 6)
    (first : 0<netWorkCharges q u 0) (middle : netWorkCharges q u 1≠0) (last : 0<netWorkCharges q u 2) :
    ¬(u 2=0 ∧ u 4=0) ∧ ¬(u 0=0 ∧ u 5=0) ∧ ¬(u 1=0 ∧ u 3=0) := by
  refine ⟨fun ⟨a,b⟩=>?_,fun ⟨a,b⟩=>?_,fun ⟨a,b⟩=>?_⟩
  · simp [netWorkCharges,a,b] at first
  · simp [netWorkCharges,a,b] at middle
  · simp [netWorkCharges,a,b] at last
end
end Ericksen.OneTwist
