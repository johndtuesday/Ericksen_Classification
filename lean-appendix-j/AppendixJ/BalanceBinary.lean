import AppendixJ.BalanceTable
import AppendixJ.PolarSystem

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open Polar
local notation "W" => Fin 6 → ℂ

def head (m p a : ℂ) := 3*a^4*p+a^2*m*p-a^2-3*m

def num (m p a : ℂ) :=
  6*a^8*p^2 + 4*a^6*m*p^2 - a^6*m*p - a^6*p^2 - 6*a^6*p - a^4*m^2*p -
    a^4*m*p^2 - 16*a^4*m*p - a^4*m - a^4*p - 6*a^2*m^2*p - a^2*m^2 - a^2*m*p +
    4*a^2*m + 6*m^2

/-- The first five cubics are multiples of x times the conic up to
one x²t coefficient. That coefficient is itself a quadratic column. -/
def multipliers (m p a : ℂ) : W :=
  ![m*(p+1)/(m+1), -(p+1)/(a*p), m*(p+1)*(a^2*p-1)/(a*p*(m+1)), 0,
    2*a*m*(p+1), 0]

def primary (m p a : ℂ) (i : Fin 6) : Binary :=
  let v := multipliers m p a i
  ⟨head m p a/((m+1)*(a^2*p+1))*v,
    2*v + (2*m/(m+1))*column0 m p a i,
    (a^2*p-1)/((p+1)*a^2)*v, 0⟩

/-- The last equation is kept before reduction by the conic. -/
def xxx (m p a : ℂ) :=
  -(p + 1)*(9*a^8*m*p^4 + 9*a^8*m*p^3 + 9*a^8*p^4 + 12*a^8*p^3 + 3*a^6*m^2*p^4 + 3*a^6*m^2*p^3 +
    3*a^6*m*p^4 - 4*a^6*m*p^3 - 11*a^6*m*p^2 - 11*a^6*p^3 - 18*a^6*p^2 - 16*a^4*m^2*p^3 -
    17*a^4*m^2*p^2 - 17*a^4*m*p^3 - 31*a^4*m*p^2 - 5*a^4*m*p - 5*a^4*p^2 - 11*a^2*m^2*p^2 -
    7*a^2*m^2*p - 7*a^2*m*p^2 - a^2*m - a^2*p - 2*a^2 - 3*m^2 - 3*m*p - 6*m)/(2*a*p*(m +
    1)^2*(a^2*p - 1)*(a^2*p + 1))

def xxt (m p a : ℂ) :=
  -(p + 1)*(3*a^4*m*p^3 + 3*a^4*m*p^2 + 3*a^4*p^3 - 12*a^4*p^2 - 71*a^2*m*p^2 + 6*a^2*p - 48*m*p
    + m + p + 2)/(a*p*(m + 1)*(a^2*p - 1))

def xtt (m p a : ℂ) :=
  -(3*a^6*m*p^4 + 3*a^6*m*p^3 + 3*a^6*p^4 + 4*a^6*p^3 - 10*a^4*m*p^3 - 11*a^4*m*p^2 - 11*a^4*p^3
    - 14*a^4*p^2 - 9*a^2*m*p^2 - 7*a^2*m*p - 7*a^2*p^2 - 4*a^2*p - m - p - 2)/(2*a^3*p*(m +
    1)*(a^2*p - 1))

def binary (m p a : ℂ) (i : Fin 6) : Binary :=
  if i = 5 then ⟨xxx m p a,xxt m p a,xtt m p a,0⟩ else primary m p a i

def factor (m p a : ℂ) := 8*((p+1)/(m+1))*m/(a*(a^2*p-1))

def B (m p a : ℂ) := 2*(m+1)*(a^2*p+1)/head m p a
def C (m p a : ℂ) := (a^2*p-1)*(a^2*p+1)*(m+1)/((p+1)*a^2*head m p a)

def offset (m p a : ℂ) := factor m p a*(num m p a/m)/head m p a
def rise (m p a : ℂ) := factor m p a*((m+1)*(a^2*p+1))*(p/m*a^4-1)/head m p a

structure Domain (m p a : ℂ) : Prop where
  hm : m ≠ 0
  hp : p ≠ 0
  jm : m+1 ≠ 0
  jp : p+1 ≠ 0
  ha : a ≠ 0
  minus : a^2*p-1 ≠ 0
  plus : a^2*p+1 ≠ 0
  lead : head m p a ≠ 0

end
end Ericksen.AppendixJ.Balance
