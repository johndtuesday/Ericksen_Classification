import Ericksen.WorkLiftedField
import Ericksen.WorkOrbitEnergy
import Ericksen.CompactIntegralFlow
namespace Ericksen.OneTwist
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Squared Euclidean length of a three-component lift. -/
def workLiftSquare (v : V) := dotProduct v v

/-- The square controls every coordinate, hence the ambient supremum norm. -/
theorem work_lift_norm_bound (v : V) : ‖v‖≤Real.sqrt (workLiftSquare v) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have one:=Finset.single_le_sum (f:=fun a=>v a*v a) (fun a _=>mul_self_nonneg (v a)) (Finset.mem_univ i)
  simpa [workLiftSquare,dotProduct,←sq,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Real.sqrt_le_sqrt one

/-- Derivative of the squared length along an arbitrary velocity. -/
theorem work_lift_square_derivative {g : ℝ → V} {t : ℝ} {v : V} (der : HasDerivAt g v t) :
    HasDerivAt (fun s=>workLiftSquare (g s)) (2*dotProduct (g t) v) t := by
  have h:=hasDerivAt_pi.mp der
  convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>(h i).mul (h i)) using 1
  simp [dotProduct,Fin.sum_univ_three];ring

/-- Radial growth coefficient for the linear lift at squared radius C. -/
def workRadialRate (d : V) (γ : ℝ) (r : Fin 2) (C : ℝ) (p : Vec 6 × V) :=
  dotProduct p.2 (workLiftField d γ r p).2 / C

/-- The modified speed equation preserves the length of the speed
variable identically. At its chosen radius it subtracts just radial growth. -/
def workSphereField (d : V) (γ : ℝ) (r : Fin 2) (C : ℝ) (p : Vec 6 × V) : Vec 6 × V :=
  ((workLiftField d γ r p).1,
   (workLiftSquare p.2/C) • (workLiftField d γ r p).2-workRadialRate d γ r C p • p.2)

/-- Smoothness of the radial coefficient on the full product space. -/
theorem work_radial_rate_smooth (d : V) (γ : ℝ) (r : Fin 2) (C : ℝ) :
    ContDiff ℝ ∞ (workRadialRate d γ r C) := by
  let p (i : Fin 3) : V →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  apply ContDiff.div_const
  apply ContDiff.sum;intro i _
  exact ((p i).contDiff.comp contDiff_snd).mul ((p i).contDiff.comp (work_lift_field_smooth d γ r).snd)

/-- The modified joint equation is smooth even away from the chosen sphere. -/
theorem work_sphere_field_smooth (d : V) (γ : ℝ) (r : Fin 2) (C : ℝ) :
    ContDiff ℝ ∞ (workSphereField d γ r C) := by
  have sq : ContDiff ℝ ∞ workLiftSquare := ContDiff.sum (s:=Finset.univ) fun i _=>
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.mul (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff
  have field:=work_lift_field_smooth d γ r
  exact field.fst.prodMk ((((sq.comp contDiff_snd).div_const C).smul field.snd).sub
    ((work_radial_rate_smooth d γ r C).smul contDiff_snd))

/-- The radial part cancels exactly at every point, including zero speed. -/
theorem work_sphere_tangent (d : V) (γ : ℝ) (r : Fin 2) (C : ℝ) (p : Vec 6 × V) :
    dotProduct p.2 (workSphereField d γ r C p).2=0 := by
  simp only [workSphereField,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,workRadialRate,workLiftSquare]
  ring

/-- The two work energies and the lift's squared radius, in one level map. -/
def workSphereIntegrals (d : V) (p : Vec 6 × V) : V :=
  ![workOrbitEnergy (fun _=>1) p.1,workOrbitEnergy d p.1,workLiftSquare p.2]

/-- All three joint first integrals are differentiable. -/
theorem work_sphere_integrals_regular (d : V) : Differentiable ℝ (workSphereIntegrals d) := by
  intro p;apply differentiableAt_pi.mpr;intro i;fin_cases i
  · exact ((work_orbit_energy_smooth (fun _=>1)).differentiable (by decide) _).comp p differentiableAt_fst
  · exact ((work_orbit_energy_smooth d).differentiable (by decide) _).comp p differentiableAt_fst
  · dsimp [workSphereIntegrals,workLiftSquare,dotProduct];fun_prop

/-- Each integral is annihilated by the modified joint field everywhere. -/
theorem work_sphere_integrals_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (C : ℝ) (p : Vec 6 × V) :
    fderiv ℝ (workSphereIntegrals d) p (workSphereField d γ r C p)=0 := by
  let v:=workSphereField d γ r C p
  let g:=fun t : ℝ=>p+t • v
  have line : HasDerivAt g v 0 := by simpa [g] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have base : g 0=p := by simp [g]
  have zero : HasDerivAt (fun t=>workSphereIntegrals d (g t)) 0 0 := by
    apply hasDerivAt_pi.mpr;intro i
    have en (w : V) (hw : w=(fun _=>1) ∨ w=d) :=
      ((work_orbit_energy_smooth w).differentiable (by decide) (g 0).1).hasFDerivAt.comp_hasDerivAt 0 line.fst
    fin_cases i
    · simpa only [base,workSphereField,workLiftField,v,work_orbit_energy_invariant pos inj r p.1 _ (Or.inl rfl)] using en _ (Or.inl rfl)
    · simpa only [base,workSphereField,workLiftField,v,work_orbit_energy_invariant pos inj r p.1 d (Or.inr rfl)] using en d (Or.inr rfl)
    · simpa only [base,v,work_sphere_tangent,mul_zero] using work_lift_square_derivative line.snd
  have full:=((work_sphere_integrals_regular d) (g 0)).hasFDerivAt.comp_hasDerivAt 0 line
  simpa [base,v] using full.unique zero

/-- The joint initial level is contained in an explicit product of bounded
balls; a single closed ball in the product suffices for Picard continuation. -/
theorem work_sphere_level_bound {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (p : Vec 6 × V) :
    ∃ R : ℝ,∀ z,workSphereIntegrals d z=workSphereIntegrals d p → z∈closedBall 0 R := by
  obtain ⟨R,_,bound⟩:=work_orbit_energy_level_bound pos inj p.1
  refine ⟨max R (Real.sqrt (workLiftSquare p.2)),?_⟩
  intro z h
  have a:=congrFun h 0;have b:=congrFun h 1;have c : workLiftSquare z.2=workLiftSquare p.2:=congrFun h 2
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le_max (bound z.1 a b) (c ▸ work_lift_norm_bound z.2)
end
end Ericksen.OneTwist
