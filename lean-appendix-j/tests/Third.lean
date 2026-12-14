import AppendixJ.ThirdFrame

open Ericksen.AppendixJ MvPolynomial
open Ericksen.AppendixJ.Pivot

variable {s u : ℝ} {a : ℂ}

-- All 24 coefficients on the ordinary chart, without a conic-root hypothesis.
example (c : Chart s u a) (i : Fin 6) :
    (Polar.readings c).binary i = Balance.binary (gap s u) (ratio s u) a i :=
  Third.binary c i

example : Balance.Profiles s u a := Third.profiles s u a

example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Transverse.PlaneTest s u a := Third.remainder c d

example (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Polar.Pairings s u a := Third.scalar_pair d

-- Even on a double root the equality of remainders retains first derivatives.
example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (r : ℂ)
    (B : Angle.conicB s u (a^2) = -(r+r)) (C : Angle.conicC s u (a^2) = r*r) :
    let f := Transverse.combined s u a
    let g := Transverse.reference s u a
    3*f.xxx*r^2+2*f.xxt*r+f.xtt = 3*g.xxx*r^2+2*g.xxt*r+g.xtt := by
  have h := Third.remainder c d
  rw [Transverse.PlaneTest,B,C] at h
  exact ((Transverse.repeated _ _ r).mp h).2

example (h : Angle.regular s u (a^2)) (nz : (Angle.alt s u).eval (a^2) ≠ 0) :
    Pencil.Cubic s u a := Third.cubic h nz

example (sp : Angle.Simple s u) (h : Angle.regular s u (a^2))
    (nz : (Angle.alt s u).eval (a^2) ≠ 0) :
    Section.CubicData (Section.shortSystem s u a) (Angle.input sp) a :=
  Third.fixed_section sp h nz

example (sp : Angle.Simple s u) :
    (Third.candidates s u).card ≤ 20 ∧ (Third.ordinaryValues s u).card ≤ 18 :=
  ⟨Third.count sp,Third.ordinary_count sp⟩

example (sp : Angle.Simple s u) (eq : (s:ℂ) = (u:ℂ)^2) :
    Third.rankValue s u = 1/u := Third.progression_value sp eq

-- For this specialization m = -2, p = -4, and both signed pivots are units.
example (i : Fin 6) :
    ∀ c : Chart (2:ℝ) (3:ℝ) 1, (Polar.readings c).binary i = Balance.binary (-2) (-4) 1 i := by
  intro c
  rw [Third.binary c]
  norm_num [gap,ratio]


-- A failed extra pivot at a genuinely ordinary point. For d=(2,1,2/3)
-- and a=1 the first independent cut has no gain. The reversed order
-- clears this failure. The two signs are tested together.
example :
    (Angle.alt 2 (2/3)).eval 1 = 0 ∧
    (Angle.alt (1/2) (1/3)).eval 1 = -3/2 ∧
    ∀ a : ℂ, a^2 = 1 → Third.mixing 2 a 1 ∉ Third.axisSet ![2,1,2/3] 2 := by
  refine ⟨by norm_num [Angle.alt,Angle.eval_step],by norm_num [Angle.alt,Angle.eval_step],?_⟩
  intro a h
  have nz : a ≠ 0 := by intro z; rw [z] at h; norm_num at h
  have sp : Angle.Simple 2 (2/3) := by constructor <;> norm_num
  change Third.direction a 1 ∉ exceptionalAngles (Angle.exceptional (2/1) ((2/3)/1))
  simp only [Third.direction,one_ne_zero,if_false,div_one]
  rw [mem_exceptionalAngles _ sp.exceptional_ne,h]
  norm_num [nz,Angle.exceptional,Angle.reduced,Angle.common,Angle.gp,Angle.gm,
    Angle.cross,Angle.D,Angle.J,Angle.L,Angle.E3,Angle.E4,Angle.H,Angle.eval_step]

variable {I : Ideal (Section.Poly 17)} [I.IsPrime]

example (sp : Angle.Simple s u) (inc : Jet.finiteIdeal (Jet.ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Section.Poly 17 ⧸ I)) :
    ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I :=
  Third.separation sp inc large

example (sp : Angle.Simple s u) (inc : Jet.finiteIdeal (Jet.ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Section.Poly 17 ⧸ I)) (nz : a ≠ 0)
    (hit : cylinderPoint a ∈ zeroLocus I) : a^2 ∈ Third.candidates s u :=
  Third.remaining_contact sp inc large nz hit

example (sp : Angle.Simple s u) (inc : Jet.finiteIdeal (Jet.ascending s u) ≤ I)
    (nz : a ≠ 0) (off : a^2 ∉ Third.candidates s u) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Section.Poly 17 ⧸ I) ≤ 3 :=
  Third.component_bound sp inc nz off hit

example (data : Third.AllChecks) : Jet.finiteTests := Third.finite data

example (sp : Angle.Simple s u) :
    (Third.framedValues s u).card ≤ 16 ∧ Third.framedValues s u ⊆ Third.ordinaryValues s u :=
  ⟨Third.framed_count sp,Third.framed_subset sp⟩

example (p : Third.AllChecks) : Third.FrameChecks := Third.frame_of_all p

#print axioms Ericksen.AppendixJ.Third.cylinder_bound
#print axioms Ericksen.AppendixJ.Third.profiles
#print axioms Ericksen.AppendixJ.Third.remainder
#print axioms Ericksen.AppendixJ.Third.separation
#print axioms Ericksen.AppendixJ.Third.frame_contact
#print axioms Ericksen.AppendixJ.Third.finite
