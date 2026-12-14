import AppendixJ.QuadReduced

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
theorem reduce0 (a m : ℂ) (mn : m ≠ 0) (x : Fin 7 → ℂ) :
    act 1 3 (on0 a m) (basic m) x = mid a m x := by
  simp [act,on0,basic,mid,div_eq_mul_inv]
  linear_combination
    (-8*x 4*(a*x 0 + x 2 + x 4)) * (mul_inv_cancel₀ mn)

theorem match0 (a m Y K l t : ℂ) (an : a ≠ 0) :
    act (-a) 3 (on1 a m) (basic m) (start a m Y K l t) = target a m Y K l t 0 := by
  simp [act,on0,on1,mid,basic,other,part5,part8,target,start,block,multiples,div_eq_mul_inv]
  linear_combination
    (-4*m*(K + l)*(5*Y + t)) * (mul_inv_cancel₀ an)

theorem match1 (a m Y K l t : ℂ) (an : a ≠ 0) (mn : m ≠ 0) :
    other a m (start a m Y K l t) = target a m Y K l t 1 := by
  simp [act,on0,on1,mid,basic,other,part5,part8,target,start,block,multiples,div_eq_mul_inv]
  linear_combination
    (-8*a*(K*(a⁻¹)^2*m - K + Y*a*(a⁻¹)^2 + 3*a^2*(a⁻¹)^2*l + a*(a⁻¹)^2*t + (a⁻¹)^2*l*m)*(K*a*(a⁻¹)^2*m + Y*a^2*(a⁻¹)^2 - Y
      + 3*a^3*(a⁻¹)^2*l + a^2*(a⁻¹)^2*t + a*(a⁻¹)^2*l*m - 3*a*l - t)) * (mul_inv_cancel₀ mn) +
      (-4*(2*K^2*a*(a⁻¹)^3*m^2 - K^2*a*a⁻¹*m + 2*K^2*(a⁻¹)^2*m^2 - K^2*m + 4*K*Y*a^2*(a⁻¹)^3*m - K*Y*a^2*a⁻¹ +
      4*K*Y*a*(a⁻¹)^2*m - K*Y*a + K*Y*a⁻¹*m + 12*K*a^3*(a⁻¹)^3*l*m - 3*K*a^3*a⁻¹*l + 4*K*a^2*(a⁻¹)^3*m*t +
      12*K*a^2*(a⁻¹)^2*l*m - K*a^2*a⁻¹*t - 3*K*a^2*l + 4*K*a*(a⁻¹)^3*l*m^2 + 4*K*a*(a⁻¹)^2*m*t - K*a*a⁻¹*l*m -
      K*a*t + 4*K*(a⁻¹)^2*l*m^2 - K*l*m + 2*Y^2*a^3*(a⁻¹)^3 + 2*Y^2*a^2*(a⁻¹)^2 + 2*Y^2*a*a⁻¹ + 2*Y^2 +
      12*Y*a^4*(a⁻¹)^3*l + 4*Y*a^3*(a⁻¹)^3*t + 12*Y*a^3*(a⁻¹)^2*l + 4*Y*a^2*(a⁻¹)^3*l*m + 4*Y*a^2*(a⁻¹)^2*t +
      9*Y*a^2*a⁻¹*l + 4*Y*a*(a⁻¹)^2*l*m + 3*Y*a*a⁻¹*t + 9*Y*a*l + Y*a⁻¹*l*m + 3*Y*t + 18*a^5*(a⁻¹)^3*l^2 +
      12*a^4*(a⁻¹)^3*l*t + 18*a^4*(a⁻¹)^2*l^2 + 12*a^3*(a⁻¹)^3*l^2*m + 2*a^3*(a⁻¹)^3*t^2 + 12*a^3*(a⁻¹)^2*l*t +
      9*a^3*a⁻¹*l^2 + 4*a^2*(a⁻¹)^3*l*m*t + 12*a^2*(a⁻¹)^2*l^2*m + 2*a^2*(a⁻¹)^2*t^2 + 6*a^2*a⁻¹*l*t +
      9*a^2*l^2 + 2*a*(a⁻¹)^3*l^2*m^2 + 4*a*(a⁻¹)^2*l*m*t + a*a⁻¹*t^2 + 6*a*l*t + 2*(a⁻¹)^2*l^2*m^2 + t^2)) *
      (mul_inv_cancel₀ an)

theorem match2 (a m Y K l t : ℂ) (an : a ≠ 0) :
    mid a m (start a m Y K l t) = target a m Y K l t 2 := by
  simp [act,on0,on1,mid,basic,other,part5,part8,target,start,block,multiples,div_eq_mul_inv]
  linear_combination
    (4*(-K*Y*a⁻¹*m + 3*K*a*a⁻¹*l*m + K*a⁻¹*m*t + 3*K*l*m + 6*Y*a^2*a⁻¹*l + 2*Y*a*a⁻¹*t + 6*Y*a*l - Y*a⁻¹*l*m
      + 2*Y*t + 18*a^3*a⁻¹*l^2 + 12*a^2*a⁻¹*l*t + 18*a^2*l^2 + 3*a*a⁻¹*l^2*m + 2*a*a⁻¹*t^2 + 12*a*l*t +
      a⁻¹*l*m*t + 3*l^2*m + 2*t^2)) * (mul_inv_cancel₀ an)

theorem match3 (a m Y K l t : ℂ) (an : a ≠ 0) (mn : m ≠ 0) :
    act 1 4 (on0 a m) (mid a m) (start a m Y K l t) = target a m Y K l t 3 := by
  simp [act,on0,on1,mid,basic,other,part5,part8,target,start,block,multiples,div_eq_mul_inv]
  linear_combination
    (-8*(K*a*(a⁻¹)^2*m - 3*K*a + Y*a^2*(a⁻¹)^2 + 3*a^3*(a⁻¹)^2*l + a^2*(a⁻¹)^2*t + a*(a⁻¹)^2*l*m - 15*a*l -
      5*t)*(K*a*(a⁻¹)^2*m + Y*a^2*(a⁻¹)^2 - Y + 3*a^3*(a⁻¹)^2*l + a^2*(a⁻¹)^2*t + a*(a⁻¹)^2*l*m - 3*a*l - t)) *
      (mul_inv_cancel₀ mn) + (-4*(4*K^2*a*(a⁻¹)^3*m^2 - 6*K^2*a*a⁻¹*m + 4*K^2*(a⁻¹)^2*m^2 - 6*K^2*m +
      8*K*Y*a^2*(a⁻¹)^3*m - 6*K*Y*a^2*a⁻¹ + 8*K*Y*a*(a⁻¹)^2*m - 6*K*Y*a + 9*K*Y*a⁻¹*m + 24*K*a^3*(a⁻¹)^3*l*m -
      18*K*a^3*a⁻¹*l + 8*K*a^2*(a⁻¹)^3*m*t + 24*K*a^2*(a⁻¹)^2*l*m - 6*K*a^2*a⁻¹*t - 18*K*a^2*l +
      8*K*a*(a⁻¹)^3*l*m^2 + 8*K*a*(a⁻¹)^2*m*t - 43*K*a*a⁻¹*l*m - 6*K*a*t + 8*K*(a⁻¹)^2*l*m^2 - 13*K*a⁻¹*m*t -
      43*K*l*m + 4*Y^2*a^3*(a⁻¹)^3 + 4*Y^2*a^2*(a⁻¹)^2 + 24*Y*a^4*(a⁻¹)^3*l + 8*Y*a^3*(a⁻¹)^3*t +
      24*Y*a^3*(a⁻¹)^2*l + 8*Y*a^2*(a⁻¹)^3*l*m + 8*Y*a^2*(a⁻¹)^2*t - 64*Y*a^2*a⁻¹*l + 8*Y*a*(a⁻¹)^2*l*m -
      22*Y*a*a⁻¹*t - 64*Y*a*l + 9*Y*a⁻¹*l*m - 22*Y*t + 36*a^5*(a⁻¹)^3*l^2 + 24*a^4*(a⁻¹)^3*l*t +
      36*a^4*(a⁻¹)^2*l^2 + 24*a^3*(a⁻¹)^3*l^2*m + 4*a^3*(a⁻¹)^3*t^2 + 24*a^3*(a⁻¹)^2*l*t - 192*a^3*a⁻¹*l^2 +
      8*a^2*(a⁻¹)^3*l*m*t + 24*a^2*(a⁻¹)^2*l^2*m + 4*a^2*(a⁻¹)^2*t^2 - 130*a^2*a⁻¹*l*t - 192*a^2*l^2 +
      4*a*(a⁻¹)^3*l^2*m^2 + 8*a*(a⁻¹)^2*l*m*t - 37*a*a⁻¹*l^2*m - 22*a*a⁻¹*t^2 - 130*a*l*t + 4*(a⁻¹)^2*l^2*m^2 -
      13*a⁻¹*l*m*t - 37*l^2*m - 22*t^2)) * (mul_inv_cancel₀ an)

theorem match4 (a m Y K l t : ℂ) (an : a ≠ 0) :
    act (-a) 4 (on1 a m) (mid a m) (start a m Y K l t) = target a m Y K l t 4 := by
  simp [act,on0,on1,mid,basic,other,part5,part8,target,start,block,multiples,div_eq_mul_inv]
  linear_combination
    (4*(4*K^2*a^2*(a⁻¹)^3*m^2 - 2*K^2*a^2*a⁻¹*m + 4*K^2*a*(a⁻¹)^2*m^2 - 2*K^2*a*m + 8*K*Y*a^3*(a⁻¹)^3*m -
      2*K*Y*a^3*a⁻¹ + 8*K*Y*a^2*(a⁻¹)^2*m - 2*K*Y*a^2 + 2*K*Y*a*a⁻¹*m - 27*K*Y*m + 24*K*a^4*(a⁻¹)^3*l*m -
      6*K*a^4*a⁻¹*l + 8*K*a^3*(a⁻¹)^3*m*t + 24*K*a^3*(a⁻¹)^2*l*m - 2*K*a^3*a⁻¹*t - 6*K*a^3*l +
      8*K*a^2*(a⁻¹)^3*l*m^2 + 8*K*a^2*(a⁻¹)^2*m*t - 32*K*a^2*a⁻¹*l*m - 2*K*a^2*t + 8*K*a*(a⁻¹)^2*l*m^2 -
      10*K*a*a⁻¹*m*t - 32*K*a*l*m - 7*K*m*t + 4*Y^2*a^4*(a⁻¹)^3 + 4*Y^2*a^3*(a⁻¹)^2 - 2*Y^2*a^2*a⁻¹ - 2*Y^2*a
      + 24*Y*a^5*(a⁻¹)^3*l + 8*Y*a^4*(a⁻¹)^3*t + 24*Y*a^4*(a⁻¹)^2*l + 8*Y*a^3*(a⁻¹)^3*l*m + 8*Y*a^3*(a⁻¹)^2*t -
      48*Y*a^3*a⁻¹*l + 8*Y*a^2*(a⁻¹)^2*l*m - 16*Y*a^2*a⁻¹*t - 48*Y*a^2*l + 2*Y*a*a⁻¹*l*m - 16*Y*a*t -
      27*Y*l*m + 36*a^6*(a⁻¹)^3*l^2 + 24*a^5*(a⁻¹)^3*l*t + 36*a^5*(a⁻¹)^2*l^2 + 24*a^4*(a⁻¹)^3*l^2*m +
      4*a^4*(a⁻¹)^3*t^2 + 24*a^4*(a⁻¹)^2*l*t - 126*a^4*a⁻¹*l^2 + 8*a^3*(a⁻¹)^3*l*m*t + 24*a^3*(a⁻¹)^2*l^2*m +
      4*a^3*(a⁻¹)^2*t^2 - 84*a^3*a⁻¹*l*t - 126*a^3*l^2 + 4*a^2*(a⁻¹)^3*l^2*m^2 + 8*a^2*(a⁻¹)^2*l*m*t -
      30*a^2*a⁻¹*l^2*m - 14*a^2*a⁻¹*t^2 - 84*a^2*l*t + 4*a*(a⁻¹)^2*l^2*m^2 - 10*a*a⁻¹*l*m*t - 30*a*l^2*m -
      14*a*t^2 - 7*l*m*t)) * (mul_inv_cancel₀ an)

end
end Ericksen.AppendixJ.Quadratic
