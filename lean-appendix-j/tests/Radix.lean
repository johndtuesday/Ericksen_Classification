import AppendixJ.RadixMinors
import AppendixJ.RadixFinite

open Ericksen.AppendixJ MvPolynomial
namespace Stage34Checks
set_option maxHeartbeats 1900000

-- Both cleared factorizations are theorems, including at singular parameters.
example : Balance.Determinants := Radix.determinants
example : Sweep.OffFormula := Radix.off
example (h u : ℝ) : (Balance.matrixOff h u).det * (u-1)^12 =
    -8053063680*h^12*u^6*(h-1)^17*(1+h*(u-1))^6*(h*u+1)*
      Balance.poly (1+h*(u-1)) u := Radix.off h u
example (i j : Fin 14) : Radix.ordinaryCheck i j = true := Radix.ordinary_all i j
example (i j : Fin 14) : Radix.specialCheck i j = true := Radix.special_all i j

-- Below, on, and above the progression, with concrete rational stretches.
example : (Balance.matrixOff (((1:ℝ)/3-1)/(2-1)) 2).det < 0 :=
  (Radix.sign_change (s := 1/3) (u := 2) (by norm_num) (by norm_num) (by norm_num)).1.mpr
    (by norm_num)
example : (Balance.matrixOff (((1:ℝ)/2-1)/(2-1)) 2).det = 0 :=
  (Radix.zero_locus (s := 1/2) (u := 2) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)
example : 0 < (Balance.matrixOff (((3:ℝ)/4-1)/(2-1)) 2).det :=
  (Radix.sign_change (s := 3/4) (u := 2) (by norm_num) (by norm_num) (by norm_num)).2.mpr
    (by norm_num)
example : (Balance.matrixOn 2).det < 0 := Sweep.progression_negative (by norm_num)

variable {s u : ℝ} {v w : ℂ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
  (n : jointNullCenter (s:ℂ) u ![1,v,w])
include hs lo hi

-- The coefficient tests refer to the original 56 by 17 Jacobian.
example : Balance.Comparisons s u := Radix.comparisons hs lo hi
example : Jet.identities s u := Radix.identities hs lo hi
example : Sweep.OneCenter s u := Radix.center hs lo hi
example : Sweep.OffAt s u := Radix.ordinary_test hs lo hi
example : (Radix.points ![(u:ℂ),1,(s:ℂ)]).card = 18 := Radix.eighteen hi hs lo
example (m : Fin 3) : (Sweep.axisSet ![(u:ℂ),1,(s:ℂ)] m).card = 6 :=
  Sweep.axis_size hi hs lo m

include n
example : Jet.ordinary s u v w = 0 ↔ s*u = 1 := Radix.ordinary_zero_iff hs lo hi n
example (on : s*u = 1) : Jet.ordinary s u v w = 0 ∧ Jet.progression s u v w ≠ 0 :=
  ⟨(Radix.ordinary_zero_iff hs lo hi n).mpr on,(Radix.actual_minors hs lo hi n).2 on⟩
example (off : s*u ≠ 1) : Jet.ordinary s u v w ≠ 0 :=
  (Radix.actual_minors hs lo hi n).1 off
example : Module.finrank ℂ (LinearMap.ker
    (Jet.matrixAt (Jet.ascending s u) (heisenbergState v w)).mulVecLin) ≤ 3 :=
  Radix.kernel_bound hs lo hi n
example : Jet.matrixAt (Jet.ascending s u) (heisenbergState v w) =
    Radix.direct (Jet.ascending s u) (centerHead v w) := by
  have x := Radix.domain hs lo hi
  exact Radix.direct_matrix ⟨x.s0,one_ne_zero,x.u0,sub_ne_zero.mp x.s1,
    sub_ne_zero.mp x.u1,(sub_ne_zero.mp x.su).symm⟩ n

omit n hs lo hi in
example : Function.Injective Radix.representative := Radix.unique_representative
omit n hs lo hi in
example (m : Fin 3) (t : Option ℂ) :
    Third.mixing m (Radix.pair m t).1 (Radix.pair m t).2 = t := Radix.pair_mixing m t

omit n hs lo hi in
example (r t : ℝ) : EndpointElimination r t (Radix.Gap.denominators r t) :=
  Radix.Gap.elimination _ _
omit n hs lo hi in
example (r t : ℝ) (r1 : r ≠ 1) (t1 : t ≠ 1) (rt : r ≠ t)
    (z : ∀ i, Radix.Gap.denominators r t i = 0) : r = 2*t-1 :=
  Radix.Gap.gap_only r1 t1 rt z
omit n hs lo hi in
example (data : Radix.Tasks) : Sweep.Tests := Radix.to_sweep data

#print axioms Ericksen.AppendixJ.Radix.Gap.elimination
#print axioms Ericksen.AppendixJ.Radix.to_sweep
#print axioms Ericksen.AppendixJ.Radix.off
#print axioms Ericksen.AppendixJ.Radix.comparisons
#print axioms Ericksen.AppendixJ.Radix.ordinary_zero_iff
#print axioms Ericksen.AppendixJ.Radix.kernel_bound
#print axioms Ericksen.AppendixJ.Radix.dimension
#print axioms Ericksen.AppendixJ.Radix.reduce_hit
end Stage34Checks
