import Ericksen.PrincipalSpinTransport
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Weighted squared norm of the three spin readings. -/
def netSpinEnergy (t s : V) := ∑ l,t l*(s l)^2

/-- Each of the three transport rows is skew for the weighted spin norm. -/
theorem net_spin_energy_cancellation {t : V} (nz : ∀ a,t a≠0) (u : Fin 3 → Fin 3 → ℝ)
    (s : V) (i : Fin 3) : ∑ l,t l*s l*netSpinRate t u s i l=0 := by
  fin_cases i <;> simp [netSpinRate,Fin.sum_univ_three] <;> field_simp [nz] <;> ring

/-- Directional differentiation of a weighted squared norm of three
scalar measurements. -/
theorem net_spin_energy_derivative (t : V) (s : Fin 3 → V → ℝ) (Z : V → V) {y : V}
    (reg : ∀ a,DifferentiableAt ℝ (s a) y) :
    along Z (fun v=>netSpinEnergy t (fun a=>s a v)) y =
      2*∑ a,t a*s a y*along Z (s a) y := by
  have ds (a : Fin 3) := (((reg a).hasFDerivAt.mul (reg a).hasFDerivAt).const_mul (t a))
  have der := (HasFDerivAt.sum (u:=Finset.univ) (fun a _=>ds a)).fderiv
  change fderiv ℝ (fun v=>∑ a,t a*(s a v)^2) y (Z y) = _
  simp_rw [pow_two]
  rw [der]
  simp [along,Fin.sum_univ_three]; ring

/-- The two spin energies are first integrals of all three physical
component fields, under the same positive simple-spectrum hypotheses. -/
theorem physical_spin_energies {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,∀ t : V,t=(fun _=>1) ∨ t=d →
      along (netComponentField X i) (fun v=>netSpinEnergy t (fun a=>netSpinReading t L X a v)) y=0 := by
  filter_upwards [net.2.2.2,law,physical_similarity_spin_transport pos inj net law] with y h rate transport
  intro i t ht
  have nz : ∀ a,t a≠0 := by rcases ht with rfl|rfl;exact fun _=>one_ne_zero;exact fun a=>(pos a).ne'
  have work:=net_similarity_work_differentiable h.1 rate.1
  have ds (a : Fin 3) : DifferentiableAt ℝ (netSpinReading t L X a) y := by
    have eq := funext fun z=>(net_spin_work_readings nz L X a z).2
    rw [eq]
    exact ((work _ _).const_mul _).sub ((work _ _).const_mul _)
  rw [net_spin_energy_derivative _ _ _ ds]
  simp_rw [fun a=>transport i a t ht]
  rw [net_spin_energy_cancellation nz,mul_zero]

/-- Recover either member of a paired work entry from its two cyclic
spin readings. Simplicity is precisely the nonzero divisor here. -/
theorem net_work_from_spins {t : V} (inj : Function.Injective t) (u : Fin 3 → Fin 3 → ℝ) (l : Fin 3) :
    let i:=l+1
    let j:=l+2
    u i j=(netWorkSpin t u l-t j*netWorkSpin (fun _=>1) u l)/(t i-t j) ∧
    u j i=(netWorkSpin t u l-t i*netWorkSpin (fun _=>1) u l)/(t i-t j) := by
  intro i j
  have ne : i≠j := by dsimp [i,j];fin_cases l <;> decide
  constructor <;> apply (eq_div_iff (sub_ne_zero.mpr (inj.ne ne))).2 <;> dsimp [netWorkSpin,i,j] <;> ring

/-- A pointwise coercivity estimate for every cyclic work pair. Fixed
energy levels bound all six works whenever the inverse weights are positive
and distinct. The constants may depend on that fixed spectrum. -/
theorem net_work_spin_bound {t : V} (pos : ∀ a,0<t a) (inj : Function.Injective t)
    (u : Fin 3 → Fin 3 → ℝ) (l : Fin 3) :
    let i:=l+1
    let j:=l+2
    let A:=netSpinEnergy (fun _=>1) (netWorkSpin (fun _=>1) u)
    let B:=netSpinEnergy t (netWorkSpin t u)
    |u i j| ≤ (Real.sqrt (B/t l)+t j*Real.sqrt A)/|t i-t j| ∧
    |u j i| ≤ (Real.sqrt (B/t l)+t i*Real.sqrt A)/|t i-t j| := by
  intro i j A B
  have bound (s v : V) (hp : ∀ a,0<v a) : |s l|≤Real.sqrt (netSpinEnergy v s/v l) := by
    have one := Finset.single_le_sum (f:=fun a=>v a*(s a)^2)
      (fun a _=>mul_nonneg (hp a).le (sq_nonneg _)) (Finset.mem_univ l)
    have sq : (s l)^2≤netSpinEnergy v s/v l := (le_div_iff₀ (hp l)).2 (by simpa [netSpinEnergy,mul_comm] using one)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt sq
  have ha : |netWorkSpin (fun _=>1) u l|≤Real.sqrt A := by simpa [A] using bound _ (fun _=>1) (fun _=>one_pos)
  have hb:=bound (netWorkSpin t u) t pos
  have row (k : Fin 3) : |netWorkSpin t u l - t k*netWorkSpin (fun _=>1) u l| ≤ Real.sqrt (B/t l)+t k*Real.sqrt A := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (pos k)]
    exact add_le_add hb (mul_le_mul_of_nonneg_left ha (pos k).le)
  obtain ⟨one,two⟩:=net_work_from_spins inj u l
  change |u (l+1) (l+2)|≤_ ∧ |u (l+2) (l+1)|≤_
  rw [one,two,abs_div,abs_div]
  exact ⟨div_le_div_of_nonneg_right (row _) (abs_nonneg _),div_le_div_of_nonneg_right (row _) (abs_nonneg _)⟩
end
end Ericksen.OneTwist
