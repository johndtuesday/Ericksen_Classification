import AppendixJ.RayLines
import AppendixJ.RayPlane

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ

variable {a b c d e f i j k A B C : ℂ}

/-- With the commutator on the third axis, the remaining two bend
entries vanish. Subtraction across the rulers separates the two
contributions even when the planar rate is isotropic. -/
theorem axial_bends {r q : ℂ} (spec : SimpleRuler A B C)
    (g : RayFlat ⟨0,0,0,i,q,r,-j,0,0⟩ i j 0 1 1 1)
    (h : RayFlat ⟨0,0,0,i,q,r,-j,0,0⟩ i j 0 A B C) :
    r = 0 ∧ q = 0 := by
  have a := g.n0
  have b := g.n1
  have d := h.n0
  have e := h.n1
  simp only [raySection,fixedSection,turnBracket] at a b d e
  have unit := mul_ne_zero spec.c (sub_ne_zero.mpr spec.ab)
  constructor
  · apply pow_eq_zero (n := 2)
    apply Or.resolve_left (mul_eq_zero.mp (show C*(A-B)*r^2 = 0 from ?_)) unit
    linear_combination (B*C*(a+b) - d - e)/4
  · apply pow_eq_zero (n := 2)
    apply Or.resolve_left (mul_eq_zero.mp (show C*(A-B)*q^2 = 0 from ?_)) unit
    linear_combination (d + e - A*C*(a+b))/4

theorem axial_line_shape (spec : SimpleRuler A B C) (nz : c ≠ 0)
    (h : LineRows 0 0 c d e f i j k A B C) :
    RayShape (lineRay 0 0 c d e f i j k) i j k := by
  have h0 := h.rate
  simp only [mul_zero,zero_add] at h0
  obtain rfl := (mul_eq_zero.mp h0).resolve_right nz
  have n := h.fst.n2
  simp only [raySection,fixedSection,turnBracket,lineRay] at n
  have z : c*f = 0 := by
    apply pow_eq_zero (n := 2)
    linear_combination -n/3
  have g := h.fst
  have u := h.snd
  simp only [lineRay,z,zero_mul,zero_add,add_zero,zero_sub,sub_zero] at g u ⊢
  obtain ⟨r,q⟩ := axial_bends spec g u
  rw [r,q]
  exact .inr (.inr (.inr ⟨rfl,rfl⟩))

/-- With two active entries in b, (R3) fixes the corresponding rates.
When f is nonzero the two mixed rows from each ruler first force d=e=0.
The third mixed row then contradicts f ≠ 0. -/
theorem two_entry_vanishing (spec : SimpleRuler A B C) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : LineRows a b 0 d e f i j k A B C) : f = 0 := by
  have h0 := (mul_eq_zero.mp h.r0).resolve_left ha
  have h1 := (mul_eq_zero.mp h.r1).resolve_left hb
  have hi : i = -2*b*f/3 := by linear_combination h0/3
  have hj : j = 2*a*f/3 := by linear_combination h1/3
  subst i j
  have u := h.fst.f0
  have v := h.fst.f1
  have w := h.fst.f2
  have U := h.snd.f0
  have V := h.snd.f1
  simp only [rayMixed,fixedMixed,turnBracket,lineRay] at u v w U V
  by_contra ne
  have de : (A-B)*a^2*f*d = 0 := by linear_combination 3*(V-B*v)/4
  have ee : (B-A)*b^2*f*e = 0 := by linear_combination 3*(U-A*u)/4
  have dz := (mul_eq_zero.mp de).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr spec.ab) (pow_ne_zero 2 ha)) ne)
  have ez := (mul_eq_zero.mp ee).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr spec.ab.symm) (pow_ne_zero 2 hb)) ne)
  subst d e
  apply mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 ne)
  linear_combination 9*w/4

theorem two_entry_shape (spec : SimpleRuler A B C) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : LineRows a b 0 d e f i j k A B C) :
    RayShape (lineRay a b 0 d e f i j k) i j k := by
  have hf := two_entry_vanishing spec ha hb h
  subst f
  have hi : i = 0 := by linear_combination ((mul_eq_zero.mp h.r0).resolve_left ha)/3
  have hj : j = 0 := by linear_combination ((mul_eq_zero.mp h.r1).resolve_left hb)/3
  subst i j
  have eq : lineRay a b 0 d e 0 0 0 k = planeRay (a*d) (b*e) (b*d-k) (a*e+k) := by
    simp [lineRay,planeRay]
  rw [eq]
  exact plane_ray_shape spec (eq ▸ h.fst) (eq ▸ h.snd)

end Ericksen.AppendixJ
