import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

def term32_0 (m : ℂ) (p : ℂ) (_a : ℂ) : ℂ :=
  -p*((m + 1)⁻¹)^2 + 2*p*((m + 1)⁻¹) - p - (p⁻¹)*((m + 1)⁻¹)^2 + (p⁻¹)*((m + 1)⁻¹) - 2*((m + 1)⁻¹)^2 +
    3*((m + 1)⁻¹) - 1

def term32_1 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -4*p*a*((m + 1)⁻¹) + 4*p*a - 4*a*((m + 1)⁻¹) + 4*a

def term32_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term32_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term32_4 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -4*p*a^2*((m + 1)⁻¹) + 4*p*a^2 - 4*a^2*((m + 1)⁻¹) + 4*a^2 + 4*(p⁻¹)*((m + 1)⁻¹) - 4*(p⁻¹) + 4*((m +
    1)⁻¹) - 4

def term32_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term32_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term32_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

theorem collect32 (m p a x t u₅ u₈ : ℂ) :
    residual32 m p a x t u₅ u₈ =
    terms (term32_0 m p a) (term32_1 m p a) (term32_2 m p a) (term32_3 m p a)
      (term32_4 m p a) (term32_5 m p a) (term32_6 m p a) (term32_7 m p a) x t u₅ u₈ := by
  simp [residual32, row32, c32, qv32, terms, term32_0, term32_1, term32_2, term32_3, term32_4, term32_5,
    term32_6, term32_7]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
