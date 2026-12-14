import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

def term113_0 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  2*p*m*a*((m + 1)⁻¹) - 2*p*m*a + 4*m*a*(p⁻¹)*((m + 1)⁻¹) + 6*m*a*((m + 1)⁻¹) - 2*m*a + 2*a*(p⁻¹)*((m +
    1)⁻¹) - 2*a*(p⁻¹) + 2*a*((m + 1)⁻¹) - 2*a

def term113_1 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  4*p*m*a^2*((m + 1)⁻¹) + 4*p*m*a^2 - 108*m*a^2*((m + 1)⁻¹) + 8*m*a^2 - 12*m*(p⁻¹)*((m + 1)⁻¹) + 132*m*((m
    + 1)⁻¹) - 172*m + 64*a^2*((m + 1)⁻¹) - 64*a^2 - 8*(p⁻¹)*((m + 1)⁻¹) + 8*(p⁻¹) - 40*((m + 1)⁻¹) + 40

def term113_2 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term113_3 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  64*m*a^2*((p + 1)⁻¹) - 64*m*a^2 - 64*m*((p + 1)⁻¹)

def term113_4 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  8*p*m*a^3 + 8*m*a^3 - 8*m*a*(p⁻¹) - 8*m*a

def term113_5 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  48*m*a^2 + 16*m*(p⁻¹)

def term113_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) : ℂ :=
  0

def term113_7 (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -16*p*m*a^3 - 48*m*a

theorem collect113 (m p a x t u₅ u₈ : ℂ) :
    residual113 m p a x t u₅ u₈ =
    terms (term113_0 m p a) (term113_1 m p a) (term113_2 m p a) (term113_3 m p a)
      (term113_4 m p a) (term113_5 m p a) (term113_6 m p a) (term113_7 m p a) x t u₅ u₈ := by
  simp [residual113, Fin.sum_univ_succ, Polar.corrections, row113, c113, qv113, row0, c0, qv0, row7, c7,
    qv7, row18, c18, qv18, row52, c52, qv52, row79, c79, qv79, terms, term113_0, term113_1,
    term113_2, term113_3, term113_4, term113_5, term113_6, term113_7]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
