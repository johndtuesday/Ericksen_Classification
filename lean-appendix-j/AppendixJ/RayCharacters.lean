import AppendixJ.RayLineShape

namespace Ericksen.AppendixJ

/-- The indicated minor vanishes for every character of C. -/
def RatePair (t : ConstantBracket) (i j k : ℂ) : Prop :=
  ∀ d e f, RayCharacter t i j k d e f → i*e = j*d

structure RateOnly (t : ConstantBracket) (i j k : ℂ) : Prop where
  fst : RatePair t i j k
  snd : RatePair (turnBracket t) j k i
  thd : RatePair (turnBracket (turnBracket t)) k i j

variable {i j k A B C : ℂ} {t : ConstantBracket}

theorem RateOnly.turn (p : RateOnly t i j k) : RateOnly (turnBracket t) j k i :=
  ⟨p.snd,p.thd,p.fst⟩

/-- Eliminate the pressure and trace multiples in two active
coordinates. No condition on the metric of the kernel plane is needed. -/
theorem rate_pair_relations (h : RaySystem t i j k A B C)
    (p : RateOnly t i j k) (hi : i ≠ 0) (hj : j ≠ 0) :
    t.q = 2*t.p ∧ t.r = 2*t.t ∧ j*t.p = -i*t.t := by
  have u := p.fst _ _ _ h.p0
  have v := p.fst _ _ _ h.p1
  have r := p.fst _ _ _ h.trace
  have q := (mul_eq_zero.mp (show j*(t.q-2*t.p) = 0 by linear_combination v+r)).resolve_left hj
  have l := (mul_eq_zero.mp (show i*(t.r-2*t.t) = 0 by linear_combination u+r)).resolve_left hi
  exact ⟨sub_eq_zero.mp q,sub_eq_zero.mp l,by linear_combination -u-j*q⟩

theorem rate_full_bends (h : RaySystem t i j k A B C) (p : RateOnly t i j k)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) : t.r = 0 ∧ t.t = 0 := by
  have l := (rate_pair_relations h p hi hj).2.1
  have r := (rate_pair_relations h.turn p.turn hj hk).1
  simp only [turnBracket] at r
  constructor
  · linear_combination -(l+2*r)/3
  · linear_combination -(2*l+r)/3

theorem rate_full_zero (h : RaySystem t i j k A B C) (p : RateOnly t i j k)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) : t = ⟨0,0,0,0,0,0,0,0,0⟩ := by
  obtain ⟨r,l⟩ := rate_full_bends h p hi hj hk
  obtain ⟨w,m⟩ := rate_full_bends h.turn p.turn hj hk hi
  obtain ⟨a,b⟩ := rate_full_bends h.turn.turn p.turn.turn hk hi hj
  simp only [turnBracket] at w m a b
  have x := (mul_eq_zero.mp (show t.x*i = 0 by
    linear_combination h.rate.fst-j*m-k*r)).resolve_right hi
  have y := (mul_eq_zero.mp (show t.y*j = 0 by
    linear_combination h.rate.snd-i*w-k*b)).resolve_right hj
  have z := (mul_eq_zero.mp (show t.z*k = 0 by
    linear_combination h.rate.thd-i*l-j*a)).resolve_right hk
  cases t
  simp only [ConstantBracket.mk.injEq]
  exact ⟨x,y,z,a,b,r,l,w,m⟩

theorem rate_single_shape (spec : SimpleRuler A B C)
    (h : RaySystem t 0 0 k A B C) (p : RateOnly t 0 0 k) (hk : k ≠ 0) :
    RayShape t 0 0 k := by
  have l := p.snd _ _ _ h.p0.turn
  have r := p.snd _ _ _ h.p2.turn
  have a := p.thd _ _ _ h.p1.turn.turn
  have b := p.thd _ _ _ h.p2.turn.turn
  have z := h.rate.thd
  simp [hk] at l r a b z
  have eq : t = planeRay t.x t.y t.m t.l := by
    cases t
    simp_all [planeRay]
  have g := h.fst
  have d := h.snd
  rw [eq] at g d ⊢
  exact plane_ray_shape spec g d

end Ericksen.AppendixJ
