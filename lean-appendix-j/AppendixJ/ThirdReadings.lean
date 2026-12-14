import AppendixJ.ThirdForms
import AppendixJ.PolarCorrection
import AppendixJ.BalanceBinary

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

/-- In the rescaled variable t the two right sides have short forms.
The factor p a² − 1 cancels out of the second. -/
def right₁ (m p a x t : ℂ) :=
  x^2*(a^2*m*p^2 + 11*a^2*p + 11*m*p + 1)/(4*(m+1)) +
    4*p*t^2*(a^2*p+1)/(p+1)

def right₂ (m p x : ℂ) := -x^2*(m*p-1)/(4*(m+1))

def fifth (m p a x t : ℂ) :=
  (right₁ m p a x t + (a^2*p+3)*right₂ m p x)/(4*(a^2*p+1))
def eighth (m p a x t : ℂ) :=
  ((3*a^2*p+1)*right₂ m p x - right₁ m p a x t)/(4*(a^2*p+1)*p*a)

def residual32 (m p a x t u₅ u₈ : ℂ) :=
  row32 m p a x t u₅ u₈

def residual35 (m p a x t u₅ u₈ : ℂ) :=
  row35 m p a x t u₅ u₈

def residual53 (m p a x t u₅ u₈ : ℂ) :=
  row53 m p a x t u₅ u₈

def residual80 (m p a x t u₅ u₈ : ℂ) :=
  row80 m p a x t u₅ u₈ -
    ∑ i, Polar.corrections m p a 80 i *
      (![row0 m p a x t u₅ u₈,row7 m p a x t u₅ u₈,row18 m p a x t u₅ u₈,
        0,0,row52 m p a x t u₅ u₈,row79 m p a x t u₅ u₈] : Fin 7 → ℂ) i

def residual113 (m p a x t u₅ u₈ : ℂ) :=
  row113 m p a x t u₅ u₈ -
    ∑ i, Polar.corrections m p a 113 i *
      (![row0 m p a x t u₅ u₈,row7 m p a x t u₅ u₈,row18 m p a x t u₅ u₈,
        0,0,row52 m p a x t u₅ u₈,row79 m p a x t u₅ u₈] : Fin 7 → ℂ) i

def residual192 (m p a x t u₅ u₈ : ℂ) :=
  row192 m p a x t u₅ u₈ -
    ∑ i, Polar.corrections m p a 192 i *
      (![row0 m p a x t u₅ u₈,row7 m p a x t u₅ u₈,row18 m p a x t u₅ u₈,
        0,0,row52 m p a x t u₅ u₈,row79 m p a x t u₅ u₈] : Fin 7 → ℂ) i

end
end Ericksen.AppendixJ.Third
