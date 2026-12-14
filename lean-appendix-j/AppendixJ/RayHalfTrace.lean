import AppendixJ.RayLines

set_option maxHeartbeats 3500000
namespace Ericksen.AppendixJ

variable {a b c d e f i j k A B C : ℂ}

/-- If both vectors are null and mutually orthogonal for the complex
bilinear ruler, their last two entries have zero alternating product. -/
theorem null_pair_minor (p : a^2+b^2+c^2 = 0) (q : d^2+e^2+f^2 = 0)
    (r : a*d+b*e+c*f = 0) : b*f-c*e = 0 := by
  apply pow_eq_zero (n := 2)
  linear_combination (e^2+f^2)*p - a^2*q + (a*d-b*e-c*f)*r

/-- Direct principal-frame proof of the half-trace obstruction in J.2.3.
Put u=(a,b,c), v=(d,e,f). If 2η+3k=0 then k=−2(u×v)/3. The trace of
the curvature block and its action on u×v determine the Gram scalars.
This proof works without dividing by either squared norm. -/
theorem half_trace_cross
    (g : RayFlat
      (lineRay a b c d e f (-2*(b*f-c*e)/3) (-2*(c*d-a*f)/3) (-2*(a*e-b*d)/3))
      (-2*(b*f-c*e)/3) (-2*(c*d-a*f)/3) (-2*(a*e-b*d)/3) 1 1 1) :
    b*f-c*e = 0 := by
  obtain ⟨n0,n1,n2,f0,f1,f2⟩ := g
  simp only [raySection,rayMixed,fixedSection,fixedMixed,lineRay,turnBracket] at n0 n1 n2 f0 f1 f2
  by_contra nz
  let P := a^2+b^2+c^2
  let Q := d^2+e^2+f^2
  let H := a*d+b*e+c*f
  have tr : 4*P*Q + 5*H^2 = 0 := by
    dsimp [P,Q,H]
    linear_combination -9*(n0+n1+n2)
  have along : (8*P*Q + H^2)*(b*f-c*e) = 0 := by
    dsimp [P,Q,H]
    linear_combination 9*((b*f-c*e)*n0 - 2*(c*d-a*f)*f2 - 2*(a*e-b*d)*f1)
  have ev := (mul_eq_zero.mp along).resolve_right nz
  have dot : H = 0 := by
    apply pow_eq_zero (n := 2)
    linear_combination (2*tr-ev)/9
  -- Contract with (0,c,-b) and (0,f,-e). Each kills one outer product.
  have left : P*(b*f-c*e)^2 = 0 := by
    dsimp [P,Q,H] at ev ⊢
    linear_combination ((b^2+c^2)*ev-9*(c^2*n1+b^2*n2+4*b*c*f0))/20
  have right : Q*(b*f-c*e)^2 = 0 := by
    dsimp [P,Q,H] at ev ⊢
    linear_combination ((e^2+f^2)*ev-9*(f^2*n1+e^2*n2+4*e*f*f0))/8
  have pp := (mul_eq_zero.mp left).resolve_right (pow_ne_zero 2 nz)
  have qq := (mul_eq_zero.mp right).resolve_right (pow_ne_zero 2 nz)
  exact nz (null_pair_minor pp qq dot)

/-- No one-dimensional commutator with η=−3k/2, including the case of a
scale covector null for both rulers. Only the first ruler is needed. -/
theorem ray_half_trace_excluded (g : RayFlat (lineRay a b c d e f i j k) i j k 1 1 1)
    (nz : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0)
    (p : 2*(b*f-c*e)+3*i = 0) (q : 2*(c*d-a*f)+3*j = 0)
    (r : 2*(a*e-b*d)+3*k = 0) : False := by
  have hi : i = -2*(b*f-c*e)/3 := by linear_combination p/3
  have hj : j = -2*(c*d-a*f)/3 := by linear_combination q/3
  have hk : k = -2*(a*e-b*d)/3 := by linear_combination r/3
  subst i j k
  rcases nz with h|h|h
  · apply h
    rw [half_trace_cross g]
    ring
  · apply h
    rw [half_trace_cross (a := b) (b := c) (c := a) (d := e) (e := f) (f := d) g.turn]
    ring
  · apply h
    rw [half_trace_cross (a := c) (b := a) (c := b) (d := f) (e := d) (f := e) g.turn.turn]
    ring

theorem line_missing_index (h : LineRows a b c d e f i j k A B C) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra! z
  exact ray_half_trace_excluded h.fst h.nz ((mul_eq_zero.mp h.r0).resolve_left z.1)
    ((mul_eq_zero.mp h.r1).resolve_left z.2.1) ((mul_eq_zero.mp h.r2).resolve_left z.2.2)

end Ericksen.AppendixJ
