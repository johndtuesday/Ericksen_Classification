import Ericksen.PolarMeasuredCompactness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Nonzero weights on either longitudinal equation preserve both reciprocal
margins of the regular two-symbol system. Signs of the weights are unrestricted. -/
theorem polar_weighted_symbol_margins {a c : Sym} {α β : ℝ} (ha : α≠0) (hb : β≠0)
    (ind : normal a c≠0) (nd : discr (normal a c)≠0) :
    normal (α • a) (β • c)≠0 ∧ discr (normal (α • a) (β • c))≠0 := by
  have e : normal (α • a) (β • c)=(α*β) • normal a c:=by
    ext i;fin_cases i <;> simp [normal,symbol,crossProduct] <;> ring
  rw [e]
  refine ⟨smul_ne_zero (mul_ne_zero ha hb) ind,?_⟩
  have eq (k : ℝ) (s : Sym) : discr (k • s)=k^2*discr s:=by simp [discr];ring
  rw [eq];exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) nd

/-- A constant weighted co-closure row can be divided by a nonzero
signed density factor. -/
theorem polar_unweight_balance {α : ℝ} (nz : α≠0) (a : Sym) (J : Rows)
    (eq : contraction (α • a) J=0) : contraction a J=0 := by
  apply (mul_eq_zero.mp (show α*contraction a J=0 by
    simpa only [contraction,Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc] using eq)).resolve_left nz

/-- A nonvanishing moving mark is impossible for finite measured connections
with the polar metric pencil, a vanishing scale fraction, and the physical
inward-ray bound. All derivative estimates after normalization, the limit and
its three homogeneous equations are derived. -/
theorem polar_measured_obstruction (b : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) (sym : N.transpose=N)
    (eig : ∃ s t : ℝ,0<s ∧ s<t ∧ ∀ z : ℝ,(N-z • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ z=s ∨ z=t)
    (α β : ℝ) (nα : α≠0) (nβ : β≠0) (raw : ℕ→P→P) (ε A : ℕ→ℝ)
    (pa : ∀ n,0<A n) (pe : ∀ n,0<ε n) (small : Tendsto (fun n=>ε n/A n) atTop (𝓝 0))
    (cover : PolarMeasuredCover (poleLogDisk b) raw ε A (α • (![1,0,1]:Sym)) (β • (![N 1 1,-N 0 1,N 0 0]:Sym)))
    (ray : ∀ t : ℝ,∃ C : ℝ,∀ l : ℝ,l<b → ∀ᶠ n in atTop,‖(A n)⁻¹ • raw n ![l,t]‖≤C*Real.exp l)
    (o : P) (inside : o∈poleLogDisk b) (mark : ℕ→P) (move : Tendsto mark atTop (𝓝 o)) :
    ¬∃ m : ℝ,0<m ∧ ∀ᶠ n in atTop,m≤‖(A n)⁻¹ • raw n (mark n)‖ := by
  rintro ⟨m,pm,lower⟩
  let a : Sym:=![1,0,1];let c : Sym:=![N 1 1,-N 0 1,N 0 0]
  have pos : 0<a 0:=by norm_num [a]
  have det : 0<discr a:=by change (0:ℝ)<1*1-0^2;norm_num
  have independent:=pole_metric_symbols_independent N sym eig
  have reg:=polar_weighted_symbol_margins nα nβ independent (normal_det_neg a c pos det independent).ne
  obtain ⟨φ,V,inc,sm,cv⟩:=polar_measured_compactness ⟨o,inside⟩ cover pa pe small.bddAbove_range reg.1 reg.2
  have keep:=polar_moving_lower_bound (v:=fun n y=>(A n)⁻¹ • raw n y)
    (pole_log_disk_open_convex b).1 inside inc move (sm o inside).continuousAt cv lower
  have law (x) (hx : x∈poleLogDisk b) :=polar_cover_limit_laws cover small inc cv hx ((sm x hx).differentiableAt (by decide))
  have bound (t : ℝ) : ∃ C : ℝ,∀ l : ℝ,l<b → ‖V ![l,t]‖≤C*Real.exp l:=by
    obtain ⟨C,hC⟩:=ray t
    refine ⟨C,?_⟩;intro l hl
    let x : P:=![l,t]
    have mem : x∈poleLogDisk b:=hl
    have value:=(cv {x} (isCompact_singleton) (singleton_subset_iff.mpr mem)).value.tendsto_at (mem_singleton x)
    exact le_of_tendsto value.norm (inc.tendsto_atTop.eventually (hC l hl))
  have zero:=pole_frozen_phase_zero b V a c pos det independent sm
    (fun x hx=>⟨(law x hx).1,polar_unweight_balance nα a _ (law x hx).2.1,polar_unweight_balance nβ c _ (law x hx).2.2⟩)
    bound o inside
  rw [zero,norm_zero] at keep;exact (not_lt_of_ge keep) pm

end
end Ericksen.Plane.Dilation
