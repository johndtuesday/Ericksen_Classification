import AppendixJ.ExactPolynomial

namespace Ericksen.AppendixJ.Exact
set_option maxHeartbeats 3300000
set_option maxRecDepth 11000
noncomputable section
local notation "V" => Fin 17 → ℂ

/-- The factors are 2, a, r, a²+1, a²+r, and r−a⁴. The last occurs
only when converting the spectral differences to a and r. -/
structure Den where
  two : ℕ := 0
  a : ℕ := 0
  r : ℕ := 0
  unit : ℕ := 0
  sum : ℕ := 0
  delta : ℕ := 0

def Den.join (p q : Den) : Den :=
  ⟨max p.two q.two,max p.a q.a,max p.r q.r,max p.unit q.unit,
   max p.sum q.sum,max p.delta q.delta⟩

def Den.plus (p q : Den) : Den :=
  ⟨p.two+q.two,p.a+q.a,p.r+q.r,p.unit+q.unit,p.sum+q.sum,p.delta+q.delta⟩

def Den.extra (p q : Den) : Den :=
  ⟨q.two-p.two,q.a-p.a,q.r-p.r,q.unit-p.unit,q.sum-p.sum,q.delta-p.delta⟩

def Den.run (a r : ℂ) (p : Den) :=
  2^p.two*a^p.a*r^p.r*(a^2+1)^p.unit*(a^2+r)^p.sum*(r-a^4)^p.delta

def Regular (a r : ℂ) := a ≠ 0 ∧ r ≠ 0 ∧ a^2+1 ≠ 0 ∧ a^2+r ≠ 0 ∧ r-a^4 ≠ 0

theorem Den.nonzero {a r : ℂ} (good : Regular a r) (d : Den) : d.run a r ≠ 0 := by
  rcases good with ⟨i,j,k,l,m⟩
  unfold Den.run
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ i))
    (pow_ne_zero _ j)) (pow_ne_zero _ k)) (pow_ne_zero _ l)) (pow_ne_zero _ m)

theorem Den.product (a r : ℂ) (p q : Den) :
    (p.plus q).run a r = p.run a r * q.run a r := by
  simp only [Den.run,plus,pow_add]
  ring

theorem Den.grow (a r : ℂ) (p q : Den) :
    (p.join q).run a r = p.run a r * (p.extra q).run a r := by
  rw [← product]
  congr 1
  simp only [plus,join,extra]
  congr 1 <;> omega

theorem Den.symm (p q : Den) : p.join q = q.join p := by
  simp only [join,max_comm]

def point (a r : ℂ) (z : V) (n : ℕ) : ℂ :=
  if n = 18 then a else if n = 17 then r else z ⟨(16-n)%17, Nat.mod_lt _ (by decide)⟩

def Poly.raise (p : Poly) : ℕ → Poly
  | 0 => .lit 1
  | n+1 => .mul p (p.raise n)

theorem Poly.raise_run (x : ℕ → ℂ) (p : Poly) (n : ℕ) :
    (p.raise n).run x = p.run x ^ n := by
  induction n with
  | zero => simp [raise,run]
  | succ n ih => rw [raise,run,ih,pow_succ']

def scaleBy (p q : Poly) (n : ℕ) : Poly :=
  if n == 0 then p else .mul p (q.raise n)

theorem scale_run (x : ℕ → ℂ) (p q : Poly) (n : ℕ) :
    (scaleBy p q n).run x = p.run x * q.run x ^ n := by
  by_cases h : n = 0 <;> simp [scaleBy,h,Poly.run,Poly.raise_run]

def Den.extend (d : Den) (p : Poly) : Poly :=
  let a := Poly.var 0
  let r := Poly.var 1
  let b := Poly.mul a a
  let f := scaleBy p (.lit 2) d.two
  let f := scaleBy f a d.a
  let f := scaleBy f r d.r
  let f := scaleBy f (.add b (.lit 1)) d.unit
  let f := scaleBy f (.add b r) d.sum
  scaleBy f (.add r (.mul (.lit (-1)) (.mul b b))) d.delta

theorem Den.extend_run (a r : ℂ) (z : V) (d : Den) (p : Poly) :
    (d.extend p).run (point a r z) = p.run (point a r z) * d.run a r := by
  simp [extend,scale_run,Poly.run,point,Den.run]
  ring

structure Frac where
  num : Poly
  den : Den

def Frac.add (p q : Frac) : Frac :=
  ⟨.add ((p.den.extra q.den).extend p.num) ((q.den.extra p.den).extend q.num),
    p.den.join q.den⟩

def Frac.mul (p q : Frac) : Frac :=
  ⟨.mul p.num q.num,p.den.plus q.den⟩

def Frac.run (a r : ℂ) (z : V) (p : Frac) :=
  p.num.run (point a r z) / p.den.run a r

theorem Frac.plus_run {a r : ℂ} (good : Regular a r) (z : V) (p q : Frac) :
    (p.add q).run a r z = p.run a r z + q.run a r z := by
  simp only [Frac.run,add,Poly.run,Den.extend_run,add_div]
  congr 1
  · rw [Den.grow]
    exact mul_div_mul_right _ _ (Den.nonzero good _)
  · rw [Den.symm,Den.grow]
    exact mul_div_mul_right _ _ (Den.nonzero good _)

theorem Frac.times_run (a r : ℂ) (z : V) (p q : Frac) :
    (p.mul q).run a r z = p.run a r z * q.run a r z := by
  simp only [Frac.run,mul,Poly.run,Den.product,div_mul_div_comm]

end
end Ericksen.AppendixJ.Exact
