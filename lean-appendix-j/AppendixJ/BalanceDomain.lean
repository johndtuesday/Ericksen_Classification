import AppendixJ.BalanceModel
import AppendixJ.PencilChart
import AppendixJ.PolarWitness

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open Pivot
variable {s u a : ℂ}

theorem chart_spectrum (c : Chart s u a) : Spectrum s u (gap s u) (ratio s u) :=
  ⟨sub_ne_zero.mpr c.spec.su,div_mul_cancel₀ _ (sub_ne_zero.mpr c.spec.su),rfl⟩

theorem domain (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Domain (gap s u) (ratio s u) a :=
  ⟨c.m,c.p,(Pencil.coordinates c).jm,(Pencil.coordinates c).jp,c.nz,
    by rw [mul_comm]; exact c.minus,by rw [mul_comm]; exact c.plus,(chart_spectrum c).head_ne d⟩

/-- At the explicit tables the test is passed on the entire indicated
open chart, including specializations where a chosen minor could drop. -/
theorem model_succeeds (c : Chart s u a) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    (model (gap s u) (ratio s u) a).succeeds (Angle.conicB s u (a^2))
      (Angle.conicC s u (a^2)) (Angle.slope s u (a^2)) := by
  have h := domain c (Angle.regular_iff.mp reg).2.2.2.2.1
  obtain ⟨e,f⟩ := model_cubic (chart_spectrum c) h
  exact (Polar.succeeds_iff _ _ _ _).mpr ⟨Polar.proposed s u a,
    fun i j _ => all_directions (chart_spectrum c) h (Polar.probe i j),
    Polar.from_pair c.spec reg alt e f⟩

end
end Ericksen.AppendixJ.Balance
