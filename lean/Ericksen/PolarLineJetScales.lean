import Ericksen.PolarWeightedLineJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics

/-- A numerical uniform absolute bound expressed in the top-filter notation. -/
theorem pole_uniform_value_bound {I : Type*} {f : I→ℝ} {K : ℝ} (b : ∀ i,|f i|≤K) :
    f =O[⊤] (1:I→ℝ) := isBigO_top.mpr ⟨K,fun i=>by simpa [Real.norm_eq_abs] using b i⟩

/-- Extract one nonnegative bound valid for all indices, including an empty family. -/
theorem pole_uniform_value_constant {I : Type*} {f : I→ℝ} (h : f =O[⊤] (1:I→ℝ)) :
    ∃ K : ℝ,0≤K ∧ ∀ i,|f i|≤K := by
  obtain ⟨K,b⟩:=isBigO_top.mp h
  exact ⟨max K 0,le_max_right ..,fun i=>(by simpa [Real.norm_eq_abs] using b i : |f i|≤K).trans (le_max_left ..)⟩

/-- A uniformly separated denominator has a bounded reciprocal at the
same derivative scale as the original family. -/
theorem pole_line_jet_inv {I : Type*} {r : I→ℝ} {f : I→ℝ→ℝ} (F : PoleLineJet r 1 f)
    {δ : ℝ} (pd : 0<δ) (gap : ∀ i,δ≤|f i 0|) : PoleLineJet r 1 f⁻¹ := by
  have nz (i) : f i 0≠0:=abs_pos.mp (pd.trans_le (gap i))
  have inv : (fun i=>(f i 0)⁻¹) =O[⊤] (1:I→ℝ):=pole_uniform_value_bound (K:=δ⁻¹) fun i=>by
    rw [abs_inv];exact inv_anti₀ pd (gap i)
  refine ⟨fun i=>(F.regular i).inv (nz i),inv,?_⟩
  have h:=((F.rates.mul inv).mul inv).neg_left
  apply (h.congr_left ?_).congr_right (fun i=>by simp)
  intro i;change -(r i*deriv (f i) 0*(f i 0)⁻¹*(f i 0)⁻¹)=r i*deriv (fun t=>(f i t)⁻¹) 0
  rw [((F.regular i).hasDerivAt.inv (nz i)).deriv];ring

/-- Ordinary bounded first derivatives give radius-weighted derivative
control whenever the radii are in the unit interval. -/
theorem pole_regular_to_scaled {I : Type*} {r : I→ℝ} (rad : ∀ i,r i∈Ioc (0:ℝ) 1)
    {f : I→ℝ→ℝ} (F : PoleLineJet 1 1 f) : PoleLineJet r 1 f := by
  have d : (fun i=>deriv (f i) 0) =O[⊤] (1:I→ℝ):=by simpa using F.rates
  have b:=pole_uniform_value_bound (f:=r) (K:=1) fun i=>by rw [abs_of_pos (rad i).1];exact (rad i).2
  exact ⟨F.regular,F.values,by simpa only [Pi.one_apply,one_mul] using b.mul d⟩

/-- A radius-sized reading with radius-sized scaled derivative has
uniformly bounded physical first derivative. Positivity cancels the radius. -/
theorem pole_small_to_regular {I : Type*} {r : I→ℝ} (rad : ∀ i,r i∈Ioc (0:ℝ) 1)
    {f : I→ℝ→ℝ} (F : PoleLineJet r r f) : PoleLineJet 1 1 f := by
  have b:=pole_uniform_value_bound (f:=r) (K:=1) fun i=>by rw [abs_of_pos (rad i).1];exact (rad i).2
  obtain ⟨K,bd⟩:=isBigO_top.mp F.rates
  refine ⟨F.regular,F.values.trans b,pole_uniform_value_bound (K:=K) fun i=>?_⟩
  have h:=bd i;simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (rad i).1] at h
  rw [mul_comm K] at h;simpa using (le_of_mul_le_mul_left h (rad i).1)

/-- Uniform estimates pass to a subfamily by precomposition of its indices. -/
theorem pole_line_jet_restrict {I J : Type*} {r w : I→ℝ} {f : I→ℝ→ℝ}
    (F : PoleLineJet r w f) (p : J→I) : PoleLineJet (r ∘ p) (w ∘ p) (f ∘ p) := by
  obtain ⟨A,a⟩:=isBigO_top.mp F.values
  obtain ⟨B,b⟩:=isBigO_top.mp F.rates
  exact ⟨fun j=>F.regular (p j),isBigO_top.mpr ⟨A,fun j=>a (p j)⟩,isBigO_top.mpr ⟨B,fun j=>b (p j)⟩⟩

end
end Ericksen.Plane.Dilation
