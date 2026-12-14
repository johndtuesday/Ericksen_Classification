import AppendixJ.ThirdAmbient
import AppendixJ.ThirdOrdinary
import AppendixJ.ThirdMoving

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

/-- Retain the endpoint, both specializations at the positive
collision, and the moving tests only over the explicit list of roots.
No ordinary fixed-section input occurs here. -/
structure Checks (s u : ℝ) (values : Finset ℂ) : Prop where
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : RelativeChecks s u values

def AllChecks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Checks s u (ordinaryValues s u)

variable {s u : ℝ}

theorem one_chart : OneChart := by
  intro r v sp I h inc large a nz hit
  exact remaining_contact sp inc large nz hit

theorem restrict (spec : Angle.Simple s u) (pos : 0 < s) (u1 : u ≠ 1) (su : s ≠ u)
    (p : Transverse.ChecksF s u) : Checks s u (ordinaryValues s u) :=
  ⟨p.quartics,p.poles,p.endpoint,
    relative_of_all spec pos u1 su (fun a nz good _ => p.moving a nz good)⟩

variable {I : Ideal (Poly 17)} {values : Finset ℂ}

theorem at_endpoint (inc : finiteIdeal (ascending s u) ≤ I) (p : Checks s u values)
    (hit : cylinderPoint 0 ∈ zeroLocus I) : ∃ d, UnmixedRows I s u hit d := by
  obtain ⟨d,e⟩ := p.endpoint
  exact ⟨d,e.elim,fun x => (e.first x).rows inc hit,fun x => (e.second x).rows inc hit,
    fun x => (e.third x).rows inc hit,fun x y => (e.gap x y).rows inc hit⟩

theorem at_mixing (spec : Angle.Simple s u) (inc : finiteIdeal (ascending s u) ≤ I)
    (p : Checks s u values) {a : ℂ} (ha : a ≠ 0) (good : a^2 ≠ 11)
    (hit : cylinderPoint a ∈ zeroLocus I)
    (mem : a^2 = -rankValue s u ∨ a^2 = rankValue s u ∨ a^2 ∈ values) :
    MixingRows I s u a (a^2) hit := by
  have m := relative_at spec p.moving ha good mem
  refine ⟨fun w x y z => (m.ordinary w x y z).rows inc hit,
    fun v w x y z => (m.plus v w x y z).rows inc hit,
    fun v w x y z => (m.minus v w x y z).rows inc hit,
    fun x y z => collision_section inc hit (p.quartics a x y z),?_,
    fun w x y z => (m.negative w x y z).rows inc hit⟩
  intro eq ua pole
  apply pole_section inc hit
  apply p.poles a eq ua
  rcases pole with f | g
  · left
    simpa using (collision_quartic_zero ua 9 26 9).mpr f
  · right
    simpa using (collision_quartic_zero ua 1 6 1).mpr (by simpa using g)

theorem chart (spec : Angle.Simple s u) [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (p : Checks s u (ordinaryValues s u)) : ChartRows I s u :=
  ⟨independent spec inc,at_endpoint inc p,fun _ ha good hit => at_mixing spec inc p ha good hit
    ((split_list spec).mp (remaining_contact spec inc large ha hit))⟩

theorem finite (data : AllChecks) : Jet.finiteTests := by
  intro s u pos up s1 u1 su I minI large _
  letI := minI.1.1
  exact chart (Angle.of_real pos up s1 u1 su) minI.1.2 large (data s u pos up s1 u1 su)

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)

/-- Transfer the finite restriction to the actual generating frame.
All axes are allowed, and the normalization is made after choosing
the chart. No assumption on the size of the contact set is used. -/
theorem frame_contact (full : F.full) (pos : F.positive) (large : 3 < Algebra.trdeg ℂ A)
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    ∃ (G : LabelFrame A) (t : ℂ), F.charts G ∧ t^2 ≠ 11 ∧
      cylinderPoint t ∈ zeroLocus G.relations ∧
      (t = 0 ∨ t^2 ∈ candidates (G.d 0 / G.d 1) (G.d 2 / G.d 1)) := by
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  refine ⟨G,t,rel,good,hit,?_⟩
  rw [p,q]
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq] at large
  exact or_iff_not_imp_left.mpr fun nt =>
    remaining_contact (Angle.of_real hs hu s1 u1 su) (Jet.normalized_le G p q) large nt hit

end
end Ericksen.AppendixJ.Third
