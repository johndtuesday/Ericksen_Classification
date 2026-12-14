import AppendixJ.UnmixDen

namespace Ericksen.AppendixJ.Unmixed.Check
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
local notation "V" => Fin 17 → ℂ

open Exact (Poly point checked)

/-- Only the displayed units are inverted. -/
inductive UnitKey where
  | two | four | a | r | unit | left | right

def UnitKey.den : UnitKey → Den
  | .two => {two:=1}
  | .four => {two:=2}
  | .a => {a:=1}
  | .r => {r:=1}
  | .unit => {unit:=1}
  | .left => {left:=1}
  | .right => {right:=1}

def UnitKey.atPoint (a r : ℂ) : UnitKey → ℂ
  | .two => 2
  | .four => 4
  | .a => a
  | .r => r
  | .unit => a-1
  | .left => r-1
  | .right => a+r-1

theorem UnitKey.sound (a r : ℂ) (k : UnitKey) : k.den.run a r = k.atPoint a r := by
  cases k <;> norm_num [den,Den.run,atPoint]

inductive Form where
  | num (n : ℕ)
  | a | r
  | y (i : ℕ)
  | recip (k : UnitKey)
  | neg (p : Form)
  | add (p q : Form)
  | sub (p q : Form)
  | mul (p q : Form)
  | pow (p : Form) (n : ℕ)

def Form.run (a r : ℂ) (z : V) : Form → ℂ
  | .num n => if n = 0 then 0 else if n = 1 then 1 else n
  | .a => a
  | .r => r
  | .y i => z ⟨i%17,Nat.mod_lt _ (by decide)⟩
  | .recip k => (k.atPoint a r)⁻¹
  | .neg p => -p.run a r z
  | .add p q => p.run a r z + q.run a r z
  | .sub p q => p.run a r z - q.run a r z
  | .mul p q => p.run a r z * q.run a r z
  | .pow p n => p.run a r z ^ n

def Frac.neg (p : Frac) : Frac := ⟨.mul (.lit (-1)) p.num,p.den⟩

def Frac.raise (p : Frac) : ℕ → Frac
  | 0 => ⟨.lit 1,{}⟩
  | n+1 => p.mul (p.raise n)

theorem Frac.neg_run (a r : ℂ) (z : V) (p : Frac) :
    p.neg.run a r z = -p.run a r z := by
  simp [neg,run,Poly.run,neg_div]

theorem Frac.raise_run (a r : ℂ) (z : V) (p : Frac) (n : ℕ) :
    (p.raise n).run a r z = p.run a r z ^ n := by
  induction n with
  | zero => simp [raise,run,Poly.run,Den.run]
  | succ n ih => rw [raise,times_run,ih,pow_succ']

def Form.clear : Form → Frac
  | .num n => ⟨.lit n,{}⟩
  | .a => ⟨.var 0,{}⟩
  | .r => ⟨.var 1,{}⟩
  | .y i => ⟨.var (i%17+2),{}⟩
  | .recip k => ⟨.lit 1,k.den⟩
  | .neg p => p.clear.neg
  | .add p q => p.clear.add q.clear
  | .sub p q => p.clear.add q.clear.neg
  | .mul p q => p.clear.mul q.clear
  | .pow p n => p.clear.raise n

theorem clear_sound {a r : ℂ} (good : Regular a r) (z : V) (p : Form) :
    p.clear.run a r z = p.run a r z := by
  induction p with
  | num n =>
    by_cases e : n = 0 <;> by_cases h : n = 1 <;>
      simp [Form.run,Form.clear,Frac.run,Den.run,Poly.run,e,h]
  | a | r => simp [Form.run,Form.clear,Frac.run,Den.run,Poly.run,point]
  | y i =>
    have hi : i%17+2 < 19 := by omega
    have g : 18-(i%17+2) ≠ 18 := by omega
    have h : 18-(i%17+2) ≠ 17 := by omega
    have e : 16-(18-(i%17+2)) = i%17 := by omega
    simp only [Form.clear,Frac.run,Poly.run,point,hi,g,h,↓reduceIte,e]
    simp [Form.run,Den.run]
  | recip k => simp [Form.run,Form.clear,Frac.run,Poly.run,UnitKey.sound]
  | neg p i => rw [Form.clear,Frac.neg_run,i,Form.run]
  | add p q i j => rw [Form.clear,Frac.plus_run good,i,j,Form.run]
  | sub p q i j => rw [Form.clear,Frac.plus_run good,Frac.neg_run,i,j,Form.run,sub_eq_add_neg]
  | mul p q i j => rw [Form.clear,Frac.times_run,i,j,Form.run]
  | pow p n i => rw [Form.clear,Frac.raise_run,i,Form.run]

def compareForms (p q : Form) := (p.sub q).clear.num.test

theorem compare_sound {a r : ℂ} (good : Regular a r) (z : V) (p q : Form)
    (test : compareForms p q = true) : p.run a r z = q.run a r z := by
  apply sub_eq_zero.mp
  rw [← Form.run,← clear_sound good,Frac.run,checked _ test,zero_div]

end
end Ericksen.AppendixJ.Unmixed.Check
