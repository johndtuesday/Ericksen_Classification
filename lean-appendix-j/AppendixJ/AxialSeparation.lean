import AppendixJ.AxialOrders
import AppendixJ.AxialMixed2
import AppendixJ.AxialMixed3
import AppendixJ.AxialAxes2
import AppendixJ.AxialAxes3
import AppendixJ.AxialPositive
import AppendixJ.PlusBinary

/-! A single extra fourth-order equation is enough once the mixed
equation has selected an axis. No assertion about its other coefficients
on the plane is necessary. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Radix
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000


variable {s u : ℝ} {a : ℂ} (G : Reduction (fullSystem s u a) collisionSlots.free)

theorem mixed_equation (h : ∀ z ∈ mixed, Matches (G.jet 3) a plane z.2) :
    ∃ f ∈ Plus.quartics G, ∀ x t : ℂ,
      eval (collisionPlane a x t) f = mixedFactor.read a 0 * (x^2*t^2) := by
  obtain ⟨f,hf,e⟩ := lift G h mixed_second mixed_third mixed_fourth
  refine ⟨f,hf,fun x t => ?_⟩
  rw [e x t trivial]
  simp [mixedGoal,read,binary]

theorem axes_equation (h : ∀ z ∈ axes, Matches (G.jet 3) a onAxes z.2) :
    ∃ g ∈ Plus.quartics G, ∀ x t : ℂ, x*t = 0 →
      eval (collisionPlane a x t) g = axesFactor.read a 0 * (x^4+t^4) := by
  obtain ⟨g,hg,e⟩ := lift G h axes_second axes_third axes_fourth
  refine ⟨g,hg,fun x t ht => ?_⟩
  rw [e x t ht]
  have cross : x^2*t^2 = 0 := by rw [← mul_pow,ht]; norm_num
  simp only [axesGoal,read,binary,pow_zero,one_mul,Nat.reduceSub,mul_one,add_zero,cross,mul_zero]
  ring

theorem separates (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1)
    (e : G.tangent = Pivot.tangent s u a)
    (hm : ∀ z ∈ mixed, Matches (G.jet 3) a plane z.2)
    (ha : ∀ z ∈ axes, Matches (G.jet 3) a onAxes z.2) :
    Plus.BinaryTest s u a := by
  obtain ⟨f,hf,m⟩ := mixed_equation G hm
  obtain ⟨g,hg,b⟩ := axes_equation G ha
  refine Plus.axes_suffice G e hf hg hg ?_ ?_ ?_
  · intro x t h
    rw [m,← mul_pow] at h
    exact pow_eq_zero ((mul_eq_zero.mp h).resolve_left (mixed_nonzero hu ua))
  · intro x h
    rw [b x 0 (mul_zero x),zero_pow (by decide : 4 ≠ 0),add_zero] at h
    exact pow_eq_zero ((mul_eq_zero.mp h).resolve_left (axes_nonzero hu ua))
  · intro t h
    rw [b 0 t (zero_mul t),zero_pow (by decide : 4 ≠ 0),zero_add] at h
    exact pow_eq_zero ((mul_eq_zero.mp h).resolve_left (axes_nonzero hu ua))

end
end Ericksen.AppendixJ.Axial
