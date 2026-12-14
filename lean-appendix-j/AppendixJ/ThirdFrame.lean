import AppendixJ.ThirdShort
import AppendixJ.ThirdBound

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 290000

/-- In the presence of a frame only sixteen ordinary squared
parameters per normalized spectrum have to be considered. -/
def FrameChecks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Checks s u (framedValues s u)

theorem frame_of_all (data : AllChecks) : FrameChecks := by
  intro s u hs hu s1 u1 su
  have p := data s u hs hu s1 u1 su
  have sub := framed_subset (Angle.of_real hs hu s1 u1 su)
  exact ⟨p.quartics,p.poles,p.endpoint,fun a nz good h => p.moving.ordinary a nz good (sub h),
    p.moving.plus,p.moving.minus,p.moving.negative⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)
    (full : F.full) (pos : F.positive) (data : FrameChecks)
    {a b : ℂ}

include full pos data

theorem finite_chart (cyl : F.cyl 2 a b) (nb : b ≠ 0) (good : (a/b)^2 ≠ 11) :
    Algebra.trdeg ℂ A ≤ 3 := by
  by_contra! large
  have mem := two_orders F one_chart full pos large cyl
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  have spec := Angle.of_real hs hu s1 u1 su
  letI := F.relations_prime
  rw [← (F.presentation full).trdeg_eq] at large
  have inc := Jet.normalized_le F p q
  have out := separation spec inc large
  have hit := F.chart_hit cyl nb
  have tests := data s u hs hu s1 u1 su
  apply not_le_of_gt large
  by_cases z : a/b = 0
  · rw [z] at hit
    obtain ⟨d,h⟩ := at_endpoint inc tests hit
    exact endpoint_component_bound _ hit out hs s1 u1 su h.elim h.first h.second h.third h.gap
  rw [direction,if_neg nb,exceptions,p,q,mem_exceptionalAngles _ spec.exceptional_ne] at mem
  have h := at_mixing spec inc tests z good hit ((split_common spec).mp (mem.resolve_left z))
  exact finite_mixing_component_bound _ _ z hit out hs hu s1 u1 su _ rfl
    h.ordinary h.plus h.minus h.quartics h.poles h.negative (fun _ _ pole => (good pole).elim)

theorem planar_bound (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl 2 a b) :
    Algebra.trdeg ℂ A ≤ 3 := by
  by_cases nb : b = 0
  · have na := nz.resolve_right (not_not.mpr nb)
    apply finite_chart (F.change false) (F.change_full false full) (F.positive_change false pos)
      data (F.exchange cyl) (neg_ne_zero.mpr na)
    rw [nb]
    norm_num
  by_cases pole : (a/b)^2 = 11
  · have na : a ≠ 0 := by intro ha; rw [ha] at pole; norm_num at pole
    apply finite_chart (F.change false) (F.change_full false full) (F.positive_change false pos)
      data (F.exchange cyl) (neg_ne_zero.mpr na)
    rw [neg_div_neg_eq,← inv_div,inv_pow,pole]
    norm_num
  exact finite_chart F full pos data cyl nb pole

theorem cylinder_bound {m : Fin 3} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    Algebra.trdeg ℂ A ≤ 3 := by
  have nw : -b ≠ 0 ∨ -a ≠ 0 := by simpa using nz.symm
  fin_cases m
  · exact planar_bound (F.change true) (F.change_full true full) (F.positive_change true pos)
      data nw (F.first_axis cyl)
  · exact planar_bound ((F.change false).change true)
      ((F.change false).change_full true (F.change_full false full))
      ((F.change false).positive_change true (F.positive_change false pos)) data nw
      ((F.change false).first_axis (F.second_axis cyl))
  · exact planar_bound F full pos data nz cyl

end
end Ericksen.AppendixJ.Third
