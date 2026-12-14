import Ericksen.NormalPressureProfile
import Ericksen.NormalPressureReadings
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The pressure identity of Lemma C.2, for the actual ambient projector pressure.
The local single-variable function represents p composed with X plus log L and
has the specified derivative at every nearby coordinate label. -/
theorem normal_spacing_profile {X n : V → V} {p L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sn : ContDiffAt ℝ 2 n (X z)) (sl : ContDiffAt ℝ 2 L z)
    (cx : normalChart X (n ∘ X) L z) (imm : ∀ᶠ y in 𝓝 z, Function.Injective (fderiv ℝ X y))
    (bal : pressureBalances (Tilt.tensor n n) p (X z)) :
    ∃ P : ℝ → ℝ, ∀ᶠ y in 𝓝 z, p (X y)+Real.log (L y)=P (y 0) ∧
      HasDerivAt P (pd 0 (Real.log ∘ L) y + L y*(shapeColumn X (n ∘ X) 1 y 1+
        shapeColumn X (n ∘ X) 2 y 2)) (y 0) := by
  let Q:=fun y=>p (X y)+Real.log (L y)
  have ct:=sx.continuousAt.tendsto
  have localRead : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ Q y ∧
      (∀ i : Fin 3, i≠0 → pd i Q y=0) ∧
      pd 0 Q y=pd 0 (Real.log ∘ L) y+L y*(shapeColumn X (n ∘ X) 1 y 1+shapeColumn X (n ∘ X) 2 y 2) := by
    filter_upwards [sx.eventually (by decide),sl.eventually (by decide),ct.eventually (sn.eventually (by decide)),
      eventually_eventually_nhds.mpr cx,imm,ct.eventually (eventually_eventually_nhds.mpr bal)] with y x l n c j b
    have dx:=x.differentiableAt (by decide)
    have dl:=l.differentiableAt (by decide)
    have pos:=c.self_of_nhds.1
    have dp:=b.self_of_nhds.1.comp y dx
    have logD:=(Real.hasDerivAt_log pos.ne').comp_hasFDerivAt y dl.hasFDerivAt
    have sum (i : Fin 3) : pd i Q y=pd i (p ∘ X) y+pd i (Real.log ∘ L) y := by
      change (fderiv ℝ (fun u=>(p ∘ X) u+(Real.log ∘ L) u) y) (basisVector i)=_
      rw [fderiv_add dp logD.differentiableAt];rfl
    obtain ⟨horizontal,normal⟩:=normal_pressure_readings x (n.differentiableAt (by decide)) dl c j b
    refine ⟨dp.add logD.differentiableAt,?_,by rw [sum,normal,add_comm]⟩
    intro i hi; rw [sum]
    have logRead : pd i (Real.log ∘ L) y=(L y)⁻¹*pd i L y := by unfold pd;rw [logD.fderiv];rfl
    rw [logRead];field_simp [pos.ne']; linarith only [horizontal i hi]
  obtain ⟨P,h⟩:=normal_coordinate_profile (localRead.mono fun _ h=>⟨h.1,h.2.1 1 (by decide),h.2.1 2 (by decide)⟩)
  refine ⟨P,?_⟩
  filter_upwards [h,localRead] with y hp r
  exact ⟨hp.1,r.2.2 ▸ hp.2⟩

end
end Ericksen.Repeated
