import Ericksen.StationaryScrewWords
import Ericksen.ScrewOrbitSpeedWeight

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The j-th axial iterate as a continuous linear observation of a tangent vector. -/
def axialMoment (B : E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n+1 => B.comp (axialMoment B n)

/-- Commuting the radial operator past j axial derivatives costs exactly j copies of the observation. -/
theorem radial_axial_moment (A B : E →L[ℝ] E) (br : ∀ u,B (A u)-A (B u)=B u)
    (n : ℕ) (u : E) : A (axialMoment B n u)=axialMoment B n (A u)-(n:ℝ) • axialMoment B n u := by
  induction n with
  | zero => simp [axialMoment]
  | succ n ih =>
    change A (B (axialMoment B n u))=B (axialMoment B n (A u))-((n+1:ℕ):ℝ) • B (axialMoment B n u)
    have step := br (axialMoment B n u)
    rw [ih,map_sub,map_smul] at step
    rw [Nat.cast_succ,add_smul,one_smul]
    abel_nf at step ⊢
    exact eq_of_sub_eq_zero (by linear_combination (norm := abel_nf) -step)

/-- The radial cubic commutes with its own operator before any tensor measurements. -/
theorem cubic_radial_commutes (A : E →L[ℝ] E) (u : E) :
    A (radialCubicResidual A u)=radialCubicResidual A (A u) := by simp [radialCubicResidual]

/-- A radial eigenfunctional of weight r acquires weight r+j on its j-th axial reading. -/
theorem axial_moment_weight (A B : E →L[ℝ] E) (br : ∀ u,B (A u)-A (B u)=B u)
    (F : E →L[ℝ] ℝ) (r : ℝ) (eig : ∀ u,F (A u)=r*F u) (n : ℕ) (u : E) :
    F (axialMoment B n (A u))=(r+n)*F (axialMoment B n u) := by
  have eq := congrArg F (radial_axial_moment A B br n u)
  rw [eig,map_sub,map_smul,smul_eq_mul] at eq
  linarith

/-- The tensor-value moments through axial order three imply the full Cartesian third-jet test. The angular and radial orders add no further tests. -/
theorem tensor_moments_give_cubic_jet {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0) :
    let o := pureCoreInclusion v
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let B := (pitchedOperator pos inj G H k l o 1 zf).toContinuousLinearMap
    (∀ u (m : ℕ),m≤3 → ∀ i j,screwWordVariation d G o (axialMoment B m (radialCubicResidual A u)).val [] i j=0) →
    ∀ u,fderiv ℝ (screwCartesianJet d G 1) o (radialCubicResidual A u).val=0 := by
  intro o A B base
  let T := idealTangent (screwLocus d G H k l) o
  let S := fun m (u : T) => axialMoment B m (radialCubicResidual A u)
  let W := fun (u : T) => screwWordVariation d G o u.val
  have br : ∀ u,B (A u)-A (B u)=B u := pitched_operator_bracket pos inj G H k l o rf zf
  have commute (m : ℕ) (u : T) : A (S m u)=S m (A u)-(m:ℝ) • S m u := by
    rw [show A (S m u)=_ from radial_axial_moment A B br m (radialCubicResidual A u),cubic_radial_commutes]
  have all (n : ℕ) : ∀ (w : List (Fin 3)),w.length=n → ∀ (m : ℕ),m+n≤3 → ∀ (u : T) i j,W (S m u) w i j=0 := by
    induction n with
    | zero =>
      intro w len m grade u i j
      rw [List.length_eq_zero_iff.mp len]
      exact base u m (by omega) i j
    | succ n ih =>
      intro w len m grade u i j
      cases w with
      | nil => simp at len
      | cons a w =>
        have len' := Nat.succ.inj len
        have low : m+n≤3 := by omega
        fin_cases a
        · have h := tangent_screw_word_meridian pos inj (S m u) 0 rf w i j
          change W (S m u) (0::w) i j=W (A (S m u)) w i j-_*W (S m u) w i j at h
          change W (S m u) (0::w) i j=0
          rw [h,ih w len' m low u i j,mul_zero,sub_zero,commute]
          change fderiv ℝ _ o ((S m (A u)).val-(m:ℝ) • (S m u).val)=0
          rw [map_sub,map_smul]
          change W (S m (A u)) w i j-(m:ℝ) • W (S m u) w i j=0
          simp only [ih w len' m low,smul_zero,sub_zero]
        · change W (S m u) (1::w) i j=0
          have h := stationary_screw_angular_variation pos inj mem zf (S m u) w i j
          change W (S m u) (1::w) i j=turnWord w i j (W (S m u)) at h
          rw [h]; exact turn_zero_of_grade _ _ _ _ fun q h a b => ih q (h.trans len') m low u a b
        · have h := tangent_screw_word_meridian pos inj (S m u) 1 zf w i j
          change W (S m u) (2::w) i j=W (S (m+1) u) w i j-(0:ℝ)*W (S m u) w i j at h
          change W (S m u) (2::w) i j=0
          rw [h,zero_mul,sub_zero]; exact ih w len' (m+1) (by omega) u i j
  intro u
  apply third_jet_zero_of_probes
  intro a b c i j
  rw [screw_probe_variation]
  let w := slotWord a (slotWord b (slotWord c []))
  have len : 0+w.length≤3 := by cases a <;> cases b <;> cases c <;> decide +revert
  exact all w.length w rfl 0 len u i j

end
end Ericksen.Plane.CylinderModes
