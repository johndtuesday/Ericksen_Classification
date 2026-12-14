import AppendixJ.GeneratorRows

namespace Ericksen.AppendixJ

/-- Table 21 in zero-based slot order. The entry in each alternative is
the derivative that the nine linear equations leave undetermined. -/
def AxisSlot (a b c : ℂ) (j : Fin 6) : Prop :=
  (a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ j = 5) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0 ∧ j = 3) ∨
    (a = 0 ∧ b = 0 ∧ c ≠ 0 ∧ j = 0)

theorem axis_or_off {a b c : ℂ} (dir : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    OffAxis a b c ∨ ∃ j, AxisSlot a b c j := by
  by_cases az : a = 0
  · by_cases bz : b = 0
    · exact .inr ⟨0,.inr (.inr ⟨az,bz,(dir.resolve_left (not_not.mpr az)).resolve_left
        (not_not.mpr bz),rfl⟩)⟩
    by_cases cz : c = 0
    · exact .inr ⟨3,.inr (.inl ⟨az,bz,cz,rfl⟩)⟩
    · exact .inl (.inr (.inr ⟨bz,cz⟩))
  by_cases bz : b = 0
  · by_cases cz : c = 0
    · exact .inr ⟨5,.inl ⟨az,bz,cz,rfl⟩⟩
    · exact .inl (.inr (.inl ⟨az,cz⟩))
  exact .inl (.inl ⟨az,bz⟩)

theorem axis_kernel {a b c h : ℂ} {j : Fin 6} (hn : h ≠ 0) (h1 : h ≠ 1)
    (axis : AxisSlot a b c j) (q : Fin 6 → ℂ) :
    generatorRows a b c h q = 0 ↔ ∀ i, i ≠ j → q i = 0 := by
  have u := sub_ne_zero.mpr h1
  have v := sub_ne_zero.mpr h1.symm
  constructor
  · intro zero i ne
    have z0 := congrFun zero 0
    have z1 := congrFun zero 1
    have z2 := congrFun zero 2
    have z3 := congrFun zero 3
    have z4 := congrFun zero 4
    have z5 := congrFun zero 5
    have z6 := congrFun zero 6
    have z7 := congrFun zero 7
    have z8 := congrFun zero 8
    rcases axis with ⟨an,rfl,rfl,rfl⟩ | ⟨rfl,bn,rfl,rfl⟩ | ⟨rfl,rfl,cn,rfl⟩
    · simp [generatorRows,an,hn] at z2 z7 z8
      simp [generatorRows,an,z7,z8] at z0 z3
      fin_cases i <;> first | assumption | exact False.elim (ne rfl)
    · simp [generatorRows,bn,hn,u] at z1 z2 z3 z5
      simp [generatorRows,bn,z3] at z7
      fin_cases i <;> first | assumption | exact False.elim (ne rfl)
    · simp [generatorRows,cn] at z0 z1 z5 z6 z8
      fin_cases i <;> first | assumption | exact False.elim (ne rfl)
  · intro rest
    funext i
    rcases axis with ⟨an,rfl,rfl,rfl⟩ | ⟨rfl,bn,rfl,rfl⟩ | ⟨rfl,rfl,cn,rfl⟩
    · fin_cases i <;> simp [generatorRows,rest 0 (by decide),rest 1 (by decide),rest 2 (by decide),
        rest 3 (by decide),rest 4 (by decide)]
    · fin_cases i <;> simp [generatorRows,rest 0 (by decide),rest 1 (by decide),rest 2 (by decide),
        rest 4 (by decide),rest 5 (by decide)]
    · fin_cases i <;> simp [generatorRows,rest 1 (by decide),rest 2 (by decide),rest 3 (by decide),
        rest 4 (by decide),rest 5 (by decide)]

/-- Three solutions to an affine higher system have zero second divided
difference after clearing differences. No division by a difference of
amplitudes is needed, so repeated roots cause no exception. -/
theorem higher_affine_relation {a b c h : ℂ} (hn : h ≠ 0)
    (dir : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (V W : Fin 6 → ℂ)
    {x y z : ℂ} {t u v : Fin 2 → ℂ}
    (tx : higherRows a b c h t = V+x • W)
    (uy : higherRows a b c h u = V+y • W)
    (vz : higherRows a b c h v = V+z • W) :
    (y-z) • t + (z-x) • u + (x-y) • v = 0 := by
  apply higher_rows_injective hn dir
  have lin : higherRows a b c h ((y-z) • t + (z-x) • u + (x-y) • v) =
      (y-z) • higherRows a b c h t + (z-x) • higherRows a b c h u +
      (x-y) • higherRows a b c h v := by
    funext i
    fin_cases i <;> simp [higherRows] <;> ring
  rw [lin,tx,uy,vz]
  funext i
  fin_cases i <;> simp [higherRows] <;> ring

/-- The weight-four row can include both remaining higher coordinates,
with coefficients fixed by the bracket. The coefficient 8 is supplied
by the registered prolongation for the relevant axis. -/
def AxisRow (L K D E : ℂ) (x : ℂ) (t : Fin 2 → ℂ) : Prop :=
  8*x^2 + L*x + K + D*t 0 + E*t 1 = 0

theorem three_axis_roots {L K D E x y z : ℂ} {t u v : Fin 2 → ℂ}
    (hx : AxisRow L K D E x t) (hy : AxisRow L K D E y u) (hz : AxisRow L K D E z v)
    (rel : (y-z) • t + (z-x) • u + (x-y) • v = 0) :
    x = y ∨ x = z ∨ y = z := by
  have a := congrFun rel 0
  have b := congrFun rel 1
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at a b
  unfold AxisRow at hx hy hz
  have tri : (x-y)*(x-z)*(y-z) = 0 := by
    linear_combination ((y-z)*hx+(z-x)*hy+(x-y)*hz-D*a-E*b)/8
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using tri

/-- At most two complete (q,t) lifts on any principal axis, conditional
on the indicated affine rows and the coefficient of the fourth-order row. -/
theorem axis_lifts_bound {a b c h : ℂ} {j : Fin 6} (hn : h ≠ 0) (h1 : h ≠ 1)
    (axis : AxisSlot a b c j) (rhs : Fin 9 → ℂ) (V W : Fin 6 → ℂ) (L K D E : ℂ)
    (S : Set ((Fin 6 → ℂ) × (Fin 2 → ℂ)))
    (rows : ∀ z ∈ S, generatorRows a b c h z.1 = rhs ∧
      higherRows a b c h z.2 = V + z.1 j • W ∧ AxisRow L K D E (z.1 j) z.2) :
    S.encard ≤ 2 := by
  have dir : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    rcases axis with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.2.1)
    · exact Or.inr (Or.inr h.2.2.1)
  have inj : Set.InjOn (fun z : (Fin 6 → ℂ) × (Fin 2 → ℂ) => z.1 j) S := by
    intro x hx y hy same
    change x.1 j = y.1 j at same
    obtain ⟨a1,a2,_⟩ := rows x hx
    obtain ⟨b1,b2,_⟩ := rows y hy
    have rest := (axis_kernel hn h1 axis (x.1-y.1)).mp
      (by rw [generator_rows_sub,a1,b1,sub_self])
    apply Prod.ext
    · funext i
      by_cases eq : i = j
      · exact eq.symm ▸ same
      · exact sub_eq_zero.mp (rest i eq)
    · apply higher_rows_injective hn dir
      rw [a2,b2,same]
  by_cases few : S.encard ≤ 1
  · exact few.trans (by norm_num)
  obtain ⟨x,y,hx,hy,ne⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge few)
  rw [← Set.encard_pair ne]
  apply Set.encard_mono
  intro z hz
  obtain ⟨_,xt,xr⟩ := rows x hx
  obtain ⟨_,yt,yr⟩ := rows y hy
  obtain ⟨_,zt,zr⟩ := rows z hz
  rcases three_axis_roots xr yr zr (higher_affine_relation hn dir V W xt yt zt) with eq | eq | eq
  · exact (ne (inj hx hy eq)).elim
  · exact Or.inl (inj hz hx eq.symm)
  · exact Or.inr (inj hz hy eq.symm)

end Ericksen.AppendixJ
