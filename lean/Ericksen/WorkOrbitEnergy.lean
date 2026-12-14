import Ericksen.WorkOrbitSpin
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The quadratic spin energy on the whole work space, for either ruler. -/
def workOrbitEnergy (t : V) (u : Vec 6) := netSpinEnergy t (workOrbitSpin t u)

/-- The work-space spin energy is a smooth quadratic function. -/
theorem work_orbit_energy_smooth (t : V) : ContDiff ℝ ∞ (workOrbitEnergy t) := by
  unfold workOrbitEnergy netSpinEnergy
  apply ContDiff.sum
  intro i _
  have pr (j : Fin 6) : ContDiff ℝ ∞ (fun u : Vec 6=>u j) := (ContinuousLinearMap.proj j : Vec 6 →L[ℝ] ℝ).contDiff
  fin_cases i <;> exact contDiff_const.mul (((contDiff_const.mul (pr _)).sub (contDiff_const.mul (pr _))).pow 2)

/-- The differential of each spin energy vanishes on either printed work
field for every six-dimensional state at positive simple spectrum. -/
theorem work_orbit_energy_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (r : Fin 2) (u : Vec 6) (t : V) (ht : t=(fun _=>1) ∨ t=d) :
    fderiv ℝ (workOrbitEnergy t) u (workOrbitField d r u)=0 := by
  let v := workOrbitField d r u
  let s := workOrbitSpin t u
  have ds:=work_orbit_spin_derivative t u v
  have each (i : Fin 3) := hasDerivAt_pi.mp ds i
  have dsq (i : Fin 3) := (((each i).mul (each i)).const_mul (t i))
  have sum:=HasDerivAt.sum (u:=Finset.univ) fun i _=>dsq i
  have dE : HasDerivAt (fun a : ℝ=>workOrbitEnergy t (u+a • v)) (∑ i,t i*(workOrbitSpin t v i*s i+s i*workOrbitSpin t v i)) 0 := by
    simpa [workOrbitEnergy,netSpinEnergy,pow_two,s,mul_comm,mul_left_comm,mul_assoc] using sum
  have line : HasDerivAt (fun a : ℝ=>u+a • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u
  have chain:=((work_orbit_energy_smooth t).differentiable (by decide) (u+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 line
  simp only [zero_smul,add_zero] at chain
  have nz : ∀ i,t i≠0 := by rcases ht with rfl|rfl;exact fun _=>one_ne_zero;exact fun i=>(pos i).ne'
  have cancel:=net_spin_energy_cancellation nz (workPairTable u) s r.castSucc
  have tr := work_orbit_spin_transport pos inj r u t ht
  change fderiv ℝ (workOrbitEnergy t) u v=0
  rw [chain.unique dE]
  change (∑ i,t i*(workOrbitSpin t (workOrbitField d r u) i*s i+s i*workOrbitSpin t (workOrbitField d r u) i))=0
  rw [tr]
  simp only [Fin.sum_univ_three] at cancel ⊢
  dsimp only [s] at *
  linear_combination 2*cancel

/-- A common level of the two spin energies is bounded in the six
physical work coordinates. Its radius depends only on the two levels
and the fixed positive simple spectrum. -/
theorem work_orbit_energy_level_bound {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (u₀ : Vec 6) : ∃ R : ℝ,0≤R ∧ ∀ u : Vec 6,
    workOrbitEnergy (fun _=>1) u=workOrbitEnergy (fun _=>1) u₀ →
    workOrbitEnergy d u=workOrbitEnergy d u₀ → ‖u‖≤R := by
  let A:=workOrbitEnergy (fun _=>1) u₀
  let B:=workOrbitEnergy d u₀
  let C (l k : Fin 3) := (Real.sqrt (B/d l)+d k*Real.sqrt A)/|d (l+1)-d (l+2)|
  let R := ∑ p : Fin 3 × Fin 3, |C p.1 p.2|
  have sum_bound (f : Fin 3 × Fin 3 → ℝ) (p : Fin 3 × Fin 3) : f p ≤ ∑ a, |f a| := by
    exact (le_abs_self _).trans (Finset.single_le_sum (f:=fun a=>|f a|) (fun a _=>abs_nonneg (f a)) (Finset.mem_univ p))
  have bound (l k : Fin 3) : C l k≤R := sum_bound (fun p=>C p.1 p.2) (l,k)
  have nonneg : 0≤R := Finset.sum_nonneg fun _ _=>abs_nonneg _
  refine ⟨R,nonneg,?_⟩
  intro u ha hb
  have pair (l : Fin 3) := net_work_spin_bound pos inj (workPairTable u) l
  have slots (l : Fin 3) : |workPairTable u (l+1) (l+2)|≤R ∧ |workPairTable u (l+2) (l+1)|≤R := by
    have p:=pair l
    unfold workOrbitEnergy at ha hb
    simp only [←work_orbit_spin_eq,ha,hb] at p
    exact ⟨p.1.trans (bound l (l+2)),p.2.trans (bound l (l+1))⟩
  apply (pi_norm_le_iff_of_nonneg nonneg).mpr
  intro i;fin_cases i
  exact (slots 2).1
  exact (slots 1).2
  exact (slots 2).2
  exact (slots 0).1
  exact (slots 1).1
  exact (slots 0).2
end
end Ericksen.OneTwist
