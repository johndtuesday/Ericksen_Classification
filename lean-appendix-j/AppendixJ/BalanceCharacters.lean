import AppendixJ.HeisenbergMinors

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

/-- Signs used to make the entries independent of both root choices.
The row character is on the cleared side of the equality. -/
def rowOffSign (v w : ℂ) : Fin 14 → ℂ :=
  ![1,v*w,v*w,v,v*w,w,v*w,1,v,1,v,1,w,1]

def colOffSign (v w : ℂ) : Fin 14 → ℂ :=
  ![v*w,1,v,w,w,v*w,1,v,w,1,v*w,1,v*w,w]

def rowOnSign (v w : ℂ) : Fin 14 → ℂ :=
  ![v,w,v*w,w,v,1,v*w,1,v,v*w,w,1,1,1]

def colOnSign (v w : ℂ) : Fin 14 → ℂ :=
  ![w,v*w,1,v,1,v*w,1,v,v*w,w,w,v,1,1]

def offScale (s h u : ℝ) : Fin 14 → ℝ :=
  ![u*(h-1)*(s),
    h*u,
    h-1,
    u*(h-1)*(s),
    h*u*(h-1)*(s),
    h*u*(h-1),
    (h-1)*(s),
    h*u*(h-1)*(s),
    1,
    u*(s),
    u*(h-1),
    h^2*u^2*(h-1)*(s),
    (h-1)*(s),
    u*(h-1)*(s)]

def onScale (u : ℝ) : Fin 14 → ℝ :=
  ![u*(u+1),
    u,
    u*(u+1),
    u^3*(u+1),
    u^3*(u+1),
    u^4*(u+1),
    u^2*(u+1),
    u^3*(u+1),
    u^3*(u+1),
    u*(u+1),
    u^2*(u+1),
    u^5*(u+1),
    u^3*(u+1),
    u^4*(u+1)^2]

theorem prod14 {A : Type} [CommMonoid A] (f : Fin 14 → A) :
    (∏ i, f i) = f 0*(f 1*(f 2*(f 3*(f 4*(f 5*(f 6*(f 7*(f 8*(f 9*(f 10*(f 11*(f 12*(f 13*1))))))))))))) := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl

variable (v w : ℂ) (s h u : ℝ)

theorem rows_off :
    (∏ i, rowOffSign v w i) = v^7*w^6 := by
  rw [prod14]
  simp [rowOffSign]
  ring

theorem rows_on :
    (∏ i, rowOnSign v w i) = v^6*w^6 := by
  rw [prod14]
  simp [rowOnSign]
  ring

theorem cols_off :
    (∏ i, colOffSign v w i) = v^6*w^8 := by
  rw [prod14]
  simp [colOffSign]
  ring

theorem cols_on :
    (∏ i, colOnSign v w i) = v^6*w^6 := by
  rw [prod14]
  simp [colOnSign]
  ring

theorem scale_off :
    (∏ i, offScale s h u i) = h^6*u^11*(h-1)^11*s^9 := by
  rw [prod14]
  simp [offScale]
  generalize h - 1 = H
  ring

theorem scale_on :
    (∏ i, onScale u i) = u^36*(u+1)^14 := by
  rw [prod14]
  simp [onScale]
  generalize u + 1 = U
  ring

end
end Ericksen.AppendixJ.Balance
