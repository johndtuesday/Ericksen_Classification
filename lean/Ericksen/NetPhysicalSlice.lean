import Ericksen.NetDefectReadings
import Ericksen.PhysicalNetIdeal
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- All six restricted readings vanish on the zero-defect slice of any
complex ideal supplied by a physical net. -/
theorem net_defect_readings_zero {I : Ideal (MvPolynomial (Fin 9) ℂ)} (law : netIdealLaws I)
    {p r v a b c : ℂ} (hx : netDefectPoint p r v a b c ∈ zeroLocus I) :
    ∀ j, netDefectReadings p r v a b c j = 0 := by
  let x := netDefectPoint p r v a b c
  have cubic (i : Fin 3) := ((net_cubic_lie_evaluation (RingHom.id ℂ) x i).trans
    (net_defect_cubic_readings p r v a b c i)).symm.trans (hx _ (law.2.1 i _ law.1))
  obtain ⟨ra,rb,rc⟩ := net_defect_bracket_readings p r v a b c
  have res (i j : Fin 3) (l m k : Fin 9) (h : netBracketResidual i j l m k ∈ I) :=
    (net_residual_evaluation (RingHom.id ℂ) x i j l m k).symm.trans (hx _ h)
  intro j
  fin_cases j
  exact cubic 0
  exact cubic 1
  exact cubic 2
  exact ra.symm.trans (res _ _ _ _ _ (law.2.2 6).1)
  exact rb.symm.trans (res _ _ _ _ _ (law.2.2 7).2.1)
  exact rc.symm.trans (res _ _ _ _ _ (law.2.2 8).2.2)

/-- Substitution of the three possible missing pairs reduces their restricted
residuals to the same five complex equations. Multiplication by I accounts
for the signs of the other two label orders. -/
theorem net_three_slice_forms {p r v a b c : ℂ} (h : ∀ j, netDefectReadings p r v a b c j = 0) :
    (p=0 → netSliceEquations r v a b c) ∧
    (r=0 → netSliceEquations p (Complex.I*v) (Complex.I*c) (-b) (Complex.I*a)) ∧
    (v=0 → netSliceEquations p r (-b) (-Complex.I*c) (Complex.I*a)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [netDefectReadings,Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h0
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h1
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h3/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h4/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h5/2
  · rintro rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h0
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -Complex.I*h2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h5/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) h4/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h3/2
  · rintro rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -Complex.I*h1
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) Complex.I*h2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h4/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h5/2
    · linear_combination (norm := ring_nf <;> norm_num [Complex.I_sq] <;> ring) -h3/2

/-- Reconstruct the nine slots from the six independent coordinates on the zero-defect slice. -/
theorem net_defect_point_eq {x : Fin 9 → ℂ} (hx : x 3+x 5=0) (hy : x 1+x 4=0) (hz : x 0+x 2=0) :
    x = netDefectPoint (x 0) (x 1) (x 5) (x 6) (x 7) (x 8) := by
  funext i; fin_cases i <;> first | rfl | change x 2 = -x 0; linear_combination hz |
    change x 3 = -x 5; linear_combination hx | change x 4 = -x 1; linear_combination hy

/-- Equation (F.3) holds on the specified actual chart cone, on exactly the
slice p=q=X=Y=0, for a neighborhood of its given physical base point. -/
theorem physical_net_slice_residuals {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0 < netRatio (fun i => (d i)⁻¹)) :
    let ρ := netRatio (fun i => (d i)⁻¹)
    let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S := netNineState e B
    ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
      ∀ x ∈ netPatchCone U S, x 0=0 → x 2=0 → x 3+x 5=0 → x 1+x 4=0 →
        netSliceEquations (x 1) (x 5) (x 6) (x 7) (x 8) := by
  intro ρ e B S
  obtain ⟨U,op,mem,h,law⟩ := physical_net_ideal_laws pos inj net ord
  refine ⟨U,op,mem,h,?_⟩
  intro x hx p q s t
  have z : x 0+x 2=0 := by rw [p,q,add_zero]
  have belongs : x ∈ zeroLocus (vanishingIdeal (netPatchCone U S)) := zeroLocus_vanishingIdeal_le _ hx
  have rows := net_defect_readings_zero law ((net_defect_point_eq s t z) ▸ belongs)
  exact (net_three_slice_forms rows).1 p
end
end Ericksen.OneTwist
