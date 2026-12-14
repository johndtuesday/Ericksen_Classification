import AppendixJ.JetRows
import AppendixJ.JetTables
import AppendixJ.OrderedMinor

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000

def ascending (s u : ℝ) : Fin 3 → ℂ := ![(s : ℂ),1,(u : ℂ)]

def ordinary (s u : ℝ) (v w : ℂ) :=
  heisenbergMinor (rows (ascending s u)) (heisenbergState v w)
    heisenbergOrdinaryRows heisenbergOrdinaryColumns

def progression (s u : ℝ) (v w : ℂ) :=
  heisenbergMinor (rows (ascending s u)) (heisenbergState v w)
    heisenbergProgressionRows heisenbergProgressionColumns

/-- Two exact arithmetic identities for the unscaled 17-coordinate
Jacobian. All multipliers are displayed. The first character v persists
in the ordinary determinant and cancels in the progression determinant. -/
def ordinaryIdentity (s u : ℝ) (v w : ℂ) : Prop :=
  let h := (s-1)/(u-1)
  ordinary s u v w * ((u^5*s^3*((1/s)*(u-1))^12 : ℝ) : ℂ) =
    v * ((8053063680*h^5*(h-1)^6*(h*u+1)*chamber (1/s-1) (u-1) : ℝ) : ℂ)

def progressionIdentity (s u : ℝ) (v w : ℂ) : Prop :=
  progression s u v w * ((u^24 : ℝ) : ℂ) =
    ((-103079215104*(u+1)^2*shifted (u-1) : ℝ) : ℂ)

/-- Only the appropriate equality is requested on each spectral domain. -/
def arithmetic (s u : ℝ) : Prop :=
  ∃ v w : ℂ, jointNullCenter s u ![1,v,w] ∧
    (s*u ≠ 1 → ordinaryIdentity s u v w) ∧
    (s*u = 1 → progressionIdentity s u v w)

variable {s u : ℝ} {v w : ℂ}

theorem root_units (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (h : jointNullCenter s u ![1,v,w]) : v ≠ 0 ∧ w ≠ 0 := by
  have e : s-1 = ((s-1)/(u-1))*(u-1) := (div_mul_cancel₀ _ (by linarith)).symm
  obtain ⟨a,b⟩ := (normalized_center_iff (s := (s : ℂ)) (u := (u : ℂ))
    (h := (((s-1)/(u-1) : ℝ) : ℂ)) (by exact_mod_cast hi.ne') (by exact_mod_cast e) v w).mp h
  obtain ⟨neg,ne,_⟩ := heisenberg_chamber hs lo hi
  constructor
  · intro z
    have bad : (((s-1)/(u-1) : ℝ) : ℂ) - 1 = 0 := by simpa [z] using a.symm
    exact ne (by exact_mod_cast bad)
  · intro z
    have bad : (((s-1)/(u-1) : ℝ) : ℂ) = 0 := by simpa [z] using b.symm
    exact neg.ne (by exact_mod_cast bad)

theorem ordinary_nonzero (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (null : jointNullCenter s u ![1,v,w]) (off : s*u ≠ 1)
    (id : ordinaryIdentity s u v w) : ordinary s u v w ≠ 0 := by
  obtain ⟨neg,ne,_,_,_,equiv,hx⟩ := heisenberg_chamber hs lo hi
  have h := mt equiv.mp off
  have pos := chamber_pos hx (sub_pos.mpr hi)
  intro z
  unfold ordinaryIdentity at id
  dsimp only at id
  rw [z,zero_mul] at id
  apply (mul_ne_zero (root_units hs lo hi null).1 _ ) id.symm
  exact_mod_cast (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num : (8053063680 : ℝ) ≠ 0) (pow_ne_zero 5 neg.ne))
    (pow_ne_zero 6 ne)) h) pos.ne')

theorem progression_nonzero (hi : 1 < u)
    (id : progressionIdentity s u v w) : progression s u v w ≠ 0 := by
  have pos := shifted_pos (sub_pos.mpr hi)
  intro z
  rw [progressionIdentity,z,zero_mul] at id
  have h : -103079215104*(u+1)^2*shifted (u-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith))) pos.ne'
  exact h (by exact_mod_cast id.symm)

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Once the identities are supplied at a single chosen center, the
same minor argument works in every algebra and every generating frame. -/
theorem ordered (F : LabelFrame A) (d : F.d = ascending s u)
    (hs : 0 < s) (lo : s < 1) (hi : 1 < u) (ids : arithmetic s u) :
    Nonempty (OrderedMinor F s u) := by
  obtain ⟨v,w,null,first,secondId⟩ := ids
  exact ⟨⟨v,w,null,rows (ascending s u),
    fun off => ordinary_nonzero hs lo hi null off (first off),
    fun on => progression_nonzero hi (secondId on),
    fun G e _ => ⟨fun _ _ => same_ruler _ G (e.trans d) _,
      fun _ _ => same_ruler _ G (e.trans d) _⟩⟩⟩

end
end Ericksen.AppendixJ.Jet
