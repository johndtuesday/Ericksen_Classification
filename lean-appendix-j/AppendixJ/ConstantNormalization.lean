import AppendixJ.ConstantMinors
import AppendixJ.CylinderParameters

namespace Ericksen.AppendixJ

/-- The eight selected derivatives of a constant frame vanish. -/
def ConstantTail (v : Fin 17 → ℂ) : Prop :=
  ∀ i : Fin 17, 9 ≤ i.val → v i = 0

/-- A constant state is determined by its repacked bracket matrix. -/
theorem constant_ext {v w : Fin 17 → ℂ} (hv : ConstantTail v) (hw : ConstantTail w)
    (eq : readConstant v = readConstant w) : v = w := by
  simp [readConstant,ConstantBracket.mk.injEq] at eq
  obtain ⟨g,e,c,b,f,i,a,d,h⟩ := eq
  funext j
  by_cases last : 9 ≤ j.val
  · exact (hv j last).trans (hw j last).symm
  fin_cases j <;> first | assumption | exact False.elim (last (by decide))

/-- The cyclic matrix of the scaled state is the scalar multiple of the
symmetric outer product of (1,v,w) with itself. -/
def centerMatrix (k v w : ℂ) : ConstantBracket :=
  ⟨k,k*v^2,k*w^2,k*(v*w),k*(v*w),k*w,k*w,k*v,k*v⟩

theorem read_scaled_center (k v w : ℂ) :
    readConstant (k • heisenbergState v w) = centerMatrix k v w := by
  simp [readConstant,centerMatrix,heisenbergState]
  repeat' first | constructor | ring

theorem scaled_center_tail (k v w : ℂ) : ConstantTail (k • heisenbergState v w) := by
  intro i last
  fin_cases i <;> simp [heisenbergState] at last ⊢

theorem constant_scale_eq (k : ℂˣ) (v : Fin 17 → ℂ) (tail : ConstantTail v) :
    scale cylinderWeight k v = (k : ℂ) • v := by
  funext i
  by_cases last : 9 ≤ i.val
  · simp [scale,tail i last]
  have weight : cylinderWeight i = 1 := by
    fin_cases i <;> first | rfl | exact False.elim (last (by decide))
  simp [scale,weight]

/-- No center chart is lost when normalizing by the bracket slot 6.
If that slot vanishes, all three weighted twist equations and the minors
force the entire constant jet to vanish. -/
theorem constant_pivot {v : Fin 17 → ℂ} {s u : ℂ} (hu : u ≠ 1)
    (tail : ConstantTail v) (nz : v ≠ 0) (h : BalancedBracket (readConstant v))
    (tr : (readConstant v).x+(readConstant v).y+(readConstant v).z = 0)
    (weighted : s*(readConstant v).x+(readConstant v).y+u*(readConstant v).z = 0)
    (g : FixedFlat (readConstant v) 1 1 1) : (readConstant v).x ≠ 0 := by
  let b := readConstant v
  intro x
  obtain ⟨pp,rr,ll⟩ := constant_principal_minors h g tr
  have z : b.z = 0 := mul_left_cancel₀ (sub_ne_zero.mpr hu)
    (by dsimp [b]; linear_combination weighted-tr-(s-1)*x)
  have y : b.y = 0 := by dsimp [b] at *; linear_combination tr-x-z
  have p : b.p = 0 := pow_eq_zero (n := 2) (pp.trans (by rw [y,zero_mul]))
  have r : b.r = 0 := pow_eq_zero (n := 2) (rr.trans (by rw [z,zero_mul]))
  have l : b.l = 0 := pow_eq_zero (n := 2) (ll.trans (by rw [y,mul_zero]))
  apply nz
  apply constant_ext tail (by intro i _; rfl)
  have q := h.pq.symm.trans p
  have t := h.rt.symm.trans r
  have m := h.lm.symm.trans l
  change b = _
  change b.x = 0 at x
  change b.q = 0 at q
  change b.t = 0 at t
  change b.m = 0 at m
  rw [show b = ConstantBracket.mk b.x b.y b.z b.p b.q b.r b.t b.l b.m from rfl,
    x,y,z,p,q,r,t,l,m]
  simp [readConstant]

/-- Dividing the first column by its leading entry supplies the two
coordinates. Symmetry and the cofactors recover every other entry. -/
theorem normalized_constant_matrix {s u : ℂ} {b : ConstantBracket} (h : BalancedBracket b)
    (g : FixedFlat b 1 1 1) (tr : b.x+b.y+b.z = 0)
    (weighted : s*b.x+b.y+u*b.z = 0) (nz : b.x ≠ 0) :
    ∃ v w : ℂ, jointNullCenter s u ![1,v,w] ∧ b = centerMatrix b.x v w := by
  obtain ⟨_,rr,ll⟩ := constant_principal_minors h g tr
  let v := b.l/b.x
  let w := b.r/b.x
  have y : b.y = b.x*v^2 := by
    dsimp [v]; field_simp; linear_combination -b.x*ll
  have z : b.z = b.x*w^2 := by
    dsimp [w]; field_simp; linear_combination -b.x*rr
  have p : b.p = b.x*(v*w) := by
    dsimp [v,w]; field_simp; linear_combination b.x*h.xp
  have r : b.r = b.x*w := (mul_div_cancel₀ b.r nz).symm
  have l : b.l = b.x*v := (mul_div_cancel₀ b.l nz).symm
  refine ⟨v,w,⟨?_,?_⟩,?_⟩
  · change (1:ℂ)^2+v^2+w^2 = 0
    apply mul_left_cancel₀ nz
    linear_combination tr-y-z
  · change s*1^2+v^2+u*w^2 = 0
    apply mul_left_cancel₀ nz
    linear_combination weighted-y-u*z
  · exact (show ConstantBracket.mk b.x b.y b.z b.p b.q b.r b.t b.l b.m =
        centerMatrix b.x v w from by
      rw [← h.pq,← h.rt,← h.lm,y,z,p,r,l]; rfl)

end Ericksen.AppendixJ
