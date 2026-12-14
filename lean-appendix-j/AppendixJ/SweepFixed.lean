import AppendixJ.SweepTests
import AppendixJ.SweepSplit

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ}

theorem generic (h : s ≠ u^2) (p : Generic s u) : Residual s u :=
  ⟨p.endpoint,fun a ok _ => p.plus a ok,fun a ok _ => p.minus a ok,
    fun _ _ e => (h e).elim,fun _ e => (h e).elim,fun _ e => (h e).elim⟩

theorem special (h : s = u^2) (p : Special s u) (un : u ≠ 0) (one : u ≠ 1) :
    Residual s u := by
  refine ⟨p.endpoint,fun _ _ ne => (ne h).elim,fun _ _ ne => (ne h).elim,
    ?_,fun a _ => p.quartics a,fun a _ => p.poles a⟩
  intro a ok _ e
  apply p.negative a ok
  have n : (u:ℂ) ≠ 0 := by exact_mod_cast un
  have v : (u:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
  rw [e,Third.rankValue,h,Complex.ofReal_pow]
  field_simp
  ring

theorem all_orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : Required s u) :
    sixOrders Residual s u := by
  obtain ⟨⟨a,b,c,d⟩,g,k⟩ := p
  obtain ⟨e,f,x,y⟩ := extreme hs hu lo
  refine ⟨generic e a,generic f b,generic x c,generic y d,?_⟩
  have sp := zero_lt_one.trans hs
  by_cases on : u*s = 1
  · exact ⟨special ((middle sp).mpr on) (k on).1 (by positivity)
      (mt (div_eq_one_iff_eq sp.ne').mp hs.ne),
      special ((middle hu).mpr ((mul_comm s u).trans on)) (k on).2 (by positivity)
        (mt (div_eq_one_iff_eq hu.ne').mp lo.ne')⟩
  · exact ⟨generic (mt (middle sp).mp on) (g on).1,
      generic (mt (middle hu).mp (fun e => on ((mul_comm u s).trans e))) (g on).2⟩

theorem one_spectrum {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (F : LabelFrame A) (full : F.full) (d : F.d = ![(s:ℂ),1,(u:ℂ)])
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : Required s u)
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    Algebra.trdeg ℂ A ≤ 3 := by
  have pos : F.positive := by
    intro i
    rw [d]
    fin_cases i
    · exact ⟨s,zero_lt_one.trans hs,rfl⟩
    · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
    · exact ⟨u,hu,rfl⟩
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  obtain ⟨x,y,l,r,hx,hy,x1,y1,xy⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq]
  by_contra! large
  have data := orders d rel l r (all_orders hs hu lo p)
  have rows := chart (Angle.of_real hx hy x1 y1 xy) (Jet.normalized_le G l r) large data
  exact (not_le_of_gt large) (rows.bound hx hy x1 y1 xy good hit)

end
end Ericksen.AppendixJ.Sweep
