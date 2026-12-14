import AppendixJ.ThirdAmbient

namespace Ericksen.AppendixJ.Radix
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- On the last axis we read a/b. On the first two we read b/a.
Use one representative for each direction, including infinity. -/
def pair (m : Fin 3) (t : Option ℂ) : ℂ × ℂ :=
  let p : ℂ × ℂ := match t with
    | none => (1,0)
    | some z => (z,1)
  if m = 2 then p else p.swap

theorem pair_nz (m : Fin 3) (t : Option ℂ) :
    (pair m t).1 ≠ 0 ∨ (pair m t).2 ≠ 0 := by
  by_cases e : m = 2 <;> cases t <;> simp [pair,e]

theorem pair_mixing (m : Fin 3) (t : Option ℂ) :
    Third.mixing m (pair m t).1 (pair m t).2 = t := by
  by_cases e : m = 2 <;> cases t <;> simp [pair,e,Third.mixing,Third.direction]

theorem normalize_pair (m : Fin 3) {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧ pair m (Third.mixing m a b) = (k*a,k*b) := by
  by_cases e : m = 2
  · by_cases x : b = 0
    · have z := nz.resolve_right (not_not.mpr x)
      exact ⟨a⁻¹,inv_ne_zero z,by simp [pair,Third.mixing,Third.direction,e,x,z]⟩
    · exact ⟨b⁻¹,inv_ne_zero x,by simp [pair,Third.mixing,Third.direction,e,x,div_eq_inv_mul]⟩
  · by_cases x : a = 0
    · have z := nz.resolve_left (not_not.mpr x)
      exact ⟨b⁻¹,inv_ne_zero z,by simp [pair,Third.mixing,Third.direction,e,x,z]⟩
    · exact ⟨a⁻¹,inv_ne_zero x,by simp [pair,Third.mixing,Third.direction,e,x,div_eq_inv_mul]⟩

abbrev Index := Σ _ : Fin 3, Option ℂ

def representative (i : Index) : Fin 17 → ℂ :=
  let p := pair i.1 i.2
  cylinderState i.1 p.1 p.2

theorem disjoint_axes {m n : Fin 3} (ne : m ≠ n) (a b : ℂ) :
    cylinderState n a b (![7,3,0] m) = 0 ∧ cylinderState n a b (![8,5,1] m) = 0 := by
  fin_cases m <;> fin_cases n <;> first | exact ⟨rfl,rfl⟩ | exact (ne rfl).elim

theorem unique_representative : Function.Injective representative := by
  rintro ⟨m,t⟩ ⟨n,q⟩ e
  change cylinderState m (pair m t).1 (pair m t).2 =
    cylinderState n (pair n q).1 (pair n q).2 at e
  have eq : m = n := by
    by_contra ne
    obtain ⟨xa,xb⟩ := disjoint_axes ne (pair n q).1 (pair n q).2
    obtain ⟨ya,yb⟩ := cylinder_parameters m (pair m t).1 (pair m t).2
    rw [e,xa] at ya
    rw [e,xb] at yb
    exact (pair_nz m t).elim (· ya.symm) (· yb.symm)
  subst n
  have k : pair m t = pair m q := cylinder_parameters_injective m e
  have t1 := pair_mixing m t
  rw [k,pair_mixing] at t1
  rw [t1]

def choices (S : Fin 3 → Finset (Option ℂ)) : Finset Index := Finset.univ.sigma S

def samples (S : Fin 3 → Finset (Option ℂ)) : Finset (Fin 17 → ℂ) :=
  (choices S).map ⟨representative,unique_representative⟩

theorem sample_size {S : Fin 3 → Finset (Option ℂ)} (e : ∀ m, (S m).card = 6) :
    (samples S).card = 18 := by
  simp [samples,choices,Finset.card_sigma,e]

local notation "P" => MvPolynomial (Fin 17) ℂ

theorem on_orbit {I : Ideal P} (graded : GradedCone I) {m : Fin 3} {a b : ℂ}
    (hit : cylinderState m a b ∈ zeroLocus I) (k : ℂ) :
    cylinderState m (k*a) (k*b) ∈ zeroLocus I := by
  let x := cylinderState m a b
  have z : I ≤ RingHom.ker (readingEval x).toRingHom := fun f hf => hit f hf
  have q := graded.orbit_closed (readingEval x) k z
  have e : orbitEval (readingEval x) k = readingEval (cylinderState m (k*a) (k*b)) := by
    ext i : 1
    rw [orbit_variable]
    simp only [readingEval,AlgHom.coe_mk,RingHom.coe_coe,eval_X,cylinderState_scale,x]
  rw [e] at q
  exact fun p hp => q hp

theorem at_sample {S : Fin 3 → Finset (Option ℂ)} {I : Ideal P} (graded : GradedCone I)
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0)
    (hit : cylinderState m a b ∈ zeroLocus I) (e : Third.mixing m a b ∈ S m) :
    ∃ x ∈ samples S, x ∈ zeroLocus I := by
  let i : Index := ⟨m,Third.mixing m a b⟩
  have h : i ∈ choices S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ m,e⟩
  refine ⟨representative i,Finset.mem_map.mpr ⟨i,h,rfl⟩,?_⟩
  obtain ⟨k,_,eq⟩ := normalize_pair m nz
  simp only [representative,i,eq]
  exact on_orbit graded hit k

end
end Ericksen.AppendixJ.Radix
