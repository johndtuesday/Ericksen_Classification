import Ericksen.InvariantPolynomialClosure

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- Common kernel of the differentials of real polynomials vanishing on
the specified set. The base point may be singular. -/
def realAlgebraicTangent (K : Set (AugmentedIndex → ℝ)) (x : AugmentedIndex → ℝ) :
    Submodule ℝ (AugmentedIndex → ℝ) :=
  ⨅ p : vanishingIdeal K,LinearMap.ker (fderiv ℝ (fun y=>eval y p.val) x).toLinearMap

theorem state_polynomial_smooth (p : MvPolynomial AugmentedIndex ℝ) :
    ContDiff ℝ 1 (fun y=>eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const (c:=c) : ContDiff ℝ 1 (fun _ : AugmentedIndex → ℝ=>c))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_apply (𝕜:=ℝ) (E:=ℝ) i)

/-- The velocity of a differentiable curve locally contained in a real
point set annihilates every polynomial differential in its vanishing ideal. -/
theorem curve_velocity_tangent (K : Set (AugmentedIndex → ℝ)) (γ : ℝ → AugmentedIndex → ℝ)
    (v : AugmentedIndex → ℝ) (t : ℝ) (inside : ∀ᶠ s in 𝓝 t,γ s∈K)
    (vel : HasDerivAt γ v t) : v∈realAlgebraicTangent K (γ t) := by
  apply (Submodule.mem_iInf _).mpr
  intro p
  have dp:=((state_polynomial_smooth p.val).differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t vel
  have zero : HasDerivAt (fun s=>eval (γ s) p.val) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (inside.mono fun s hs=>p.property _ hs)
  exact dp.unique zero

/-- At a point with tangent dimension at most two, two independent
velocities of curves in the set span the full real algebraic tangent. -/
theorem independent_curves_span_tangent (K : Set (AugmentedIndex → ℝ)) (x : AugmentedIndex → ℝ)
    (v : Fin 2 → AugmentedIndex → ℝ) (ind : LinearIndependent ℝ v)
    (curves : ∀ i,∃ γ : ℝ → AugmentedIndex → ℝ,γ 0=x ∧ (∀ᶠ t in 𝓝 0,γ t∈K) ∧ HasDerivAt γ (v i) 0)
    (dim : Module.finrank ℝ (realAlgebraicTangent K x)≤2) :
    Submodule.span ℝ (range v)=realAlgebraicTangent K x ∧ Module.finrank ℝ (realAlgebraicTangent K x)=2 := by
  have le : Submodule.span ℝ (range v)≤realAlgebraicTangent K x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨γ,hx,inside,vel⟩:=curves i
    rw [←hx]; exact curve_velocity_tangent K γ _ 0 inside vel
  have two : Module.finrank ℝ (Submodule.span ℝ (range v))=2 := by simpa using finrank_span_eq_card ind
  have eq:=Submodule.eq_of_le_of_finrank_le le (by rwa [two])
  exact ⟨eq,eq ▸ two⟩

/-- For the paper's polynomial-field setting, absence of an axial zero
forces independence at every point of the compact set. Only forward
axial trajectories are needed for this implication. -/
theorem compact_polynomial_zero_or_independent (K : Set (AugmentedIndex → ℝ))
    (A B : AugmentedIndex → MvPolynomial AugmentedIndex ℝ) (compact : IsCompact K)
    (bracket : ∀ x∈K,fderiv ℝ (polynomialVelocity B) x (polynomialVelocity A x)-
      fderiv ℝ (polynomialVelocity A) x (polynomialVelocity B x)=polynomialVelocity B x)
    (curves : ∀ x∈K,∃ γ : ℝ → AugmentedIndex → ℝ,γ 0=x ∧
      ∀ t,0≤t → γ t∈K ∧ HasDerivAt γ (polynomialVelocity B (γ t)) t) :
    (∃ x∈K,polynomialVelocity B x=0) ∨
      ∀ x∈K,LinearIndependent ℝ ![polynomialVelocity B x,polynomialVelocity A x] := by
  by_cases all : ∀ x∈K,LinearIndependent ℝ ![polynomialVelocity B x,polynomialVelocity A x]
  · exact Or.inr all
  push_neg at all
  obtain ⟨x,hx,dep⟩:=all
  obtain ⟨γ,base,h⟩:=curves x hx
  have smooth (F : AugmentedIndex → MvPolynomial AugmentedIndex ℝ) : ContDiff ℝ 1 (polynomialVelocity F) :=
    contDiff_pi.mpr fun i=>state_polynomial_smooth (F i)
  exact Or.inl (compact_axial_zero_of_rank_drop K _ _ γ compact ((smooth A).differentiable (by norm_num))
    (smooth B) (fun t ht=>(h t ht).1) (fun t ht=>(h t ht).2) bracket (base ▸ dep))

end
end Ericksen.Plane
