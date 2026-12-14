import Ericksen.WeakMeridianEnergy

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- For a symmetric uniformly elliptic bounded Borel quotient, the two-dimensional weak
equation and C/r gradient bound force the phase to be constant throughout the open half-plane. -/
theorem weak_quotient_liouville {A ψ H C} (h : WeakQuotientEquation A ψ H C)
    {lo : ℝ} (hl : 0<lo) (sym : ∀ y : P,0<y 0 → ∀ i j,A y i j=A y j i)
    (lower : ∀ y : P,0<y 0 → ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j) :
    ∃ c : ℝ,EqOn ψ (fun _=>c) {y | 0<y 0} :=
  weighted_half_plane_liouville_of_energy_family h hl sym lower

/-- For fixed ellipticity constants, one strict factor contracts the range on every
concentric quarter ball for every weak quotient, uniformly in its center and radius. -/
theorem weak_quotient_quarter_contraction (lo H : ℝ) (hl : 0<lo) (hH : 0≤H) :
    ∃ θ : ℝ,0<θ ∧ θ<1 ∧ ∀ {A ψ C},WeakQuotientEquation A ψ H C →
      (∀ y : P,0<y 0 → ∀ i j,A y i j=A y j i) →
      (∀ y : P,0<y 0 → ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j) →
      ∀ (c : Space) {R a b : ℝ},0<R → a≤b → ballRange (scalarLift ψ) c R a b →
      ∃ s t : ℝ,a≤s ∧ s≤t ∧ t≤b ∧ t-s≤θ*(b-a) ∧ ballRange (scalarLift ψ) c (R/4) s t :=
  lifted_quarter_contraction_of_energy_family (Law:=WeakQuotientEquation) lo H hl hH

/-- The quotient equation ignores the chosen coefficient representative on null sets
and outside the positive half-plane. -/
theorem quotient_balance_congr_ae {A B : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ}
    (eq : ∀ᵐ y : P,0<y 0 → A y=B y) (weak : quotientMeridianBalance A ψ) :
    quotientMeridianBalance B ψ := by
  intro t ct hc cut
  apply Eq.trans _ (weak t ct hc cut)
  apply integral_congr_ae
  filter_upwards [eq] with y hy
  by_cases pos : 0<y 0
  · simp only [meridianWork,quotientFlux,hy pos]
  · obtain ⟨ε,ep,z⟩ := cut
    simp [meridianWork,cut_fderiv_zero z ((not_lt.mp pos).trans_lt ep)]

/-- On the open half-plane a single Borel representative can be chosen simultaneously
for all entries. Symmetry, the entry bound, and ellipticity then hold at every positive
radius, including points exceptional for the initial coefficients. -/
theorem elliptic_meridian_representative {A : P→Fin 2→Fin 2→ℝ} {lo H : ℝ} (hl : 0<lo) (hH : 0≤H)
    (meas : ∀ i j,AEMeasurable (fun y=>A y i j) (volume.restrict {y : P | 0<y 0}))
    (bounds : ∀ᵐ y ∂volume.restrict {y : P | 0<y 0},
      (∀ i j,A y i j=A y j i ∧ |A y i j|≤H) ∧
      ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j) :
    ∃ B : P→Fin 2→Fin 2→ℝ,(∀ i j,Measurable (fun y=>B y i j)) ∧
      (∀ᵐ y : P,0<y 0 → A y=B y) ∧ ∀ y : P,0<y 0 →
      (∀ i j,B y i j=B y j i ∧ |B y i j|≤max lo H) ∧
      ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*B y i j*v j := by
  classical
  let U : Set P := {y | 0<y 0}
  let μ := (volume : Measure P).restrict U
  let D (y : P) (i j : Fin 2) := (meas i j).mk _ y
  have same : ∀ᵐ y ∂μ,A y=D y := by
    have h : ∀ i j,∀ᵐ y ∂μ,A y i j=D y i j := fun i j=>(meas i j).ae_eq_mk
    filter_upwards [ae_all_iff.mpr fun i=>ae_all_iff.mpr (h i)] with y eq
    exact funext fun i=>funext (eq i)
  let good (y : P) := A y=D y ∧ (∀ i j,A y i j=A y j i ∧ |A y i j|≤H) ∧
    ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j
  have ae : ∀ᵐ y ∂μ,good y := same.and bounds
  obtain ⟨N,sub,mN,zN⟩ := exists_measurable_superset_of_null (ae_iff.mp ae)
  let B (y : P) (i j : Fin 2) := if y∈N then (if i=j then lo else 0) else D y i j
  refine ⟨B,fun i j=>Measurable.ite mN measurable_const (meas i j).measurable_mk,?_,?_⟩
  · apply (ae_restrict_iff' (isOpen_lt continuous_const (continuous_apply (0:Fin 2))).measurableSet).mp
    filter_upwards [same,show ∀ᵐ y ∂μ,y∉N from ae_iff.mpr (by simpa using zN)] with y eq hy
    simpa [B,hy] using eq
  · intro y _
    by_cases hy : y∈N
    · refine ⟨fun i j=>⟨by simp [B,hy,eq_comm],?_⟩,?_⟩
      · by_cases h : i=j <;> simp [B,hy,h,abs_of_pos hl,le_max_left,le_max_of_le_right hH]
      · intro v
        simp [B,hy,Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    · have g : good y := by by_contra h;exact hy (sub h)
      have b : B y=A y := by simpa [B,hy] using g.1.symm
      rw [b]
      exact ⟨fun i j=>⟨(g.2.1 i j).1,(g.2.1 i j).2.trans (le_max_right ..)⟩,g.2.2⟩

/-- Measurability, symmetry, boundedness, and ellipticity are needed only almost
everywhere on positive radius. The conclusion holds at every positive-radius point. -/
theorem ae_weak_quotient_liouville {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {lo H C : ℝ}
    (hl : 0<lo) (hH : 0≤H) (hC : 0≤C)
    (meas : ∀ i j,AEMeasurable (fun y=>A y i j) (volume.restrict {y : P | 0<y 0}))
    (bounds : ∀ᵐ y ∂volume.restrict {y : P | 0<y 0},
      (∀ i j,A y i j=A y j i ∧ |A y i j|≤H) ∧
      ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    (weak : quotientMeridianBalance A ψ) : ∃ c : ℝ,EqOn ψ (fun _=>c) {y | 0<y 0} := by
  obtain ⟨B,mb,eq,bb⟩ := elliptic_meridian_representative hl hH meas bounds
  have h : WeakQuotientEquation B ψ (max lo H) C :=
    ⟨le_max_of_le_right hH,hC,mb,fun y hy i j=>((bb y hy).1 i j).2,reg,grad,quotient_balance_congr_ae eq weak⟩
  exact weak_quotient_liouville h hl (fun y hy i j=>((bb y hy).1 i j).1) (fun y hy=>(bb y hy).2)

end
end Ericksen.Variable

