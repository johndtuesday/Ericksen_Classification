import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

def term80_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_1 (m : ℂ) (_p : ℂ) (a : ℂ) : ℂ :=
  -128*a*((m + 1)⁻¹) + 128*a

def term80_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term80_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

theorem collect80 (m p a x t u₅ u₈ : ℂ) :
    residual80 m p a x t u₅ u₈ =
    terms (term80_0 m p a) (term80_1 m p a) (term80_2 m p a) (term80_3 m p a)
      (term80_4 m p a) (term80_5 m p a) (term80_6 m p a) (term80_7 m p a) x t u₅ u₈ := by
  simp [residual80, Fin.sum_univ_succ, Polar.corrections, row80, c80, qv80, row0, c0, qv0, row7, c7, qv7,
    row18, c18, qv18, terms, term80_0, term80_1, term80_2, term80_3, term80_4, term80_5, term80_6,
    term80_7]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
