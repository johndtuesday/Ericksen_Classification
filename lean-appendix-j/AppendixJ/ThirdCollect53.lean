import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

def term53_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term53_1 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -4*p*a^2*((m + 1)⁻¹) + 4*p*a^2 - 4*a^2*((m + 1)⁻¹) + 4*a^2 + 4*(p⁻¹)*((m + 1)⁻¹) - 4*(p⁻¹) + 4*((m +
    1)⁻¹) - 4

def term53_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term53_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term53_4 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -4*p*a^3*((m + 1)⁻¹) + 4*p*a^3 - 4*a^3*((m + 1)⁻¹) + 4*a^3 + 4*a*(p⁻¹)*((m + 1)⁻¹) - 4*a*(p⁻¹) + 4*a*((m
    + 1)⁻¹) - 4*a

def term53_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term53_6 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -4*p*a^2*((m + 1)⁻¹) + 4*p*a^2 - 4*a^2*((m + 1)⁻¹) + 4*a^2 + 4*(p⁻¹)*((m + 1)⁻¹) - 4*(p⁻¹) + 4*((m +
    1)⁻¹) - 4

def term53_7 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

theorem collect53 (m p a x t u₅ u₈ : ℂ) :
    residual53 m p a x t u₅ u₈ =
    terms (term53_0 m p a) (term53_1 m p a) (term53_2 m p a) (term53_3 m p a)
      (term53_4 m p a) (term53_5 m p a) (term53_6 m p a) (term53_7 m p a) x t u₅ u₈ := by
  simp [residual53, row53, c53, qv53, terms, term53_0, term53_1, term53_2, term53_3, term53_4, term53_5,
    term53_6, term53_7]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
