import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

def term35_0 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -p*a*((m + 1)⁻¹) + p*a - a*(p⁻¹)*((m + 1)⁻¹) - 2*a*((m + 1)⁻¹) + a

def term35_1 (_m : ℂ) (p : ℂ) (_a : ℂ) : ℂ :=
  -4*(p⁻¹) - 4

def term35_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term35_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term35_4 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term35_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term35_6 (_m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  4*p*a^2 + 4*a^2 - 4*(p⁻¹) - 4

def term35_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

theorem collect35 (m p a x t u₅ u₈ : ℂ) :
    residual35 m p a x t u₅ u₈ =
    terms (term35_0 m p a) (term35_1 m p a) (term35_2 m p a) (term35_3 m p a)
      (term35_4 m p a) (term35_5 m p a) (term35_6 m p a) (term35_7 m p a) x t u₅ u₈ := by
  simp [residual35, row35, c35, qv35, terms, term35_0, term35_1, term35_2, term35_3, term35_4, term35_5,
    term35_6, term35_7]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
