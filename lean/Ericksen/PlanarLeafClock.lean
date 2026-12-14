import Ericksen.RankOneAxisContinuation
import Ericksen.RepeatedPlanarSpacing
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- In the pressure-normalized chart, zero physical shape forces both
horizontal derivatives of the oriented normal and the clock derivative of
the lapse to vanish. All three equations hold on the same open germ. -/
theorem planar_clock_rates {X n : V→V} {L : V→ℝ} {A : V→Mat} {m s : ℝ}
    (ds : m≠s) (sx : ContDiffAt ℝ 3 X 0) (sn : ContDiffAt ℝ 3 n (X 0)) (sl : ContDiffAt ℝ 3 L 0)
    (chart : normalChart X (n ∘ X) L 0) (line : ∀ᶠ y in 𝓝 (X 0),simpleLineProjector m s (A y)=vecMulVec (n y) (n y))
    (flat : ∀ᶠ y in 𝓝 (X 0),¬nonplanarProjector A m s y)
    (leaf : ∀ᶠ y in 𝓝 (0:V),(∀ i : Fin 3,i≠0 → (A (X y)).mulVec (pd i X y)=m • pd i X y) ∧ clockSpacingAt X (n ∘ X) L y)
    (unit : ∀ᶠ y in 𝓝 (X 0),dot (n y) (n y)=1) :
    ∀ᶠ y in 𝓝 (0:V),(∀ i : Fin 3,i≠0 → pd i (n ∘ X) y=0) ∧ pd 0 L y=0 := by
  have lim:=sx.continuousAt.tendsto
  filter_upwards [sx.eventually (by decide),sl.eventually (by decide),lim.eventually (sn.eventually (by decide)),chart,leaf,lim.eventually flat,lim.eventually ((unit.and line).eventually_nhds)] with y dX dL dn ch f inactive germs
  have d:=dn.differentiableAt (by decide)
  have null (i : Fin 3) (hi : i≠0) : pd i (n ∘ X) y=0:=by
    unfold pd;rw [fderiv_comp y d (dX.differentiableAt (by decide)),ContinuousLinearMap.comp_apply]
    by_contra h
    apply inactive
    exact (nonplanar_projector_iff ds d germs).mpr ⟨pd i X y,(dotProduct_comm ..).trans (ch.2.2.2 i hi),h⟩
  have col (i : Fin 3) (hi : i≠0):shapeColumn X (n ∘ X) i y=0:=by simp [shapeColumn,null i hi]
  have logeq:=f.2.2.2
  rw [col 1 (by decide),col 2 (by decide),ruling_log_partial (dL.differentiableAt (by decide)) ch.1.ne' 0] at logeq
  exact ⟨null,by simpa [ch.1.ne'] using logeq⟩

/-- A vector reading with two zero leaf derivatives equals its transverse
clock section throughout a neighborhood, with both leaf labels free. -/
theorem planar_freeze_leaf {N : V→V} (s : ContDiffAt ℝ 1 N 0)
    (h : ∀ᶠ y in 𝓝 (0:V),∀ i : Fin 3,i≠0 → pd i N y=0) :
    ∀ᶠ y in 𝓝 (0:V),N y=N (y 0 • basisVector 0) := by
  have freeze (j : Fin 3) (hj : j≠0) (i : Fin 3) :=ruling_freeze_axis (F:=fun y=>N y i) j (by
    filter_upwards [s.eventually (by decide),h] with y d z
    have der:=hasFDerivAt_pi'.mp (d.differentiableAt (by decide)).hasFDerivAt i
    exact ⟨der.differentiableAt,(DFunLike.congr_fun der.fderiv _).trans (congrFun (z j hj) i)⟩)
  have a:=Filter.eventually_all.mpr (freeze 1 (by decide))
  have b:=Filter.eventually_all.mpr (freeze 2 (by decide))
  have lim : Tendsto (rulingErase 1) (𝓝 0) (𝓝 0):=by simpa using (rulingErase 1).continuous.tendsto (0:V)
  filter_upwards [a,lim.eventually b] with y e f
  have eq : rulingErase 2 (rulingErase 1 y)=y 0 • basisVector 0:=by ext i;fin_cases i <;> simp [rulingErase,basisVector]
  rw [←eq];funext i;exact (e i).trans (f i)

/-- In a nonsingular normal chart the only vectors perpendicular to both
leaf coordinate velocities are scalar multiples of the unit normal. -/
theorem planar_annihilator {X N : V→V} {L : V→ℝ} {y a : V} (c : normalChart X N L y)
    (rank : Function.Injective (fderiv ℝ X y)) (h : ∀ i : Fin 3,i≠0 → dot a (pd i X y)=0) :
    a=dot a (N y) • N y := by
  let w:=a-dot a (N y) • N y
  have tan : dot w (N y)=0:=by
    change dotProduct (_-_) _=0;rw [sub_dotProduct,smul_dotProduct,show dotProduct (N y) (N y)=1 from c.self_of_nhds.2.1];simp [dot,dotProduct]
  have per (i : Fin 3) (hi : i≠0) : dotProduct w (pd i X y)=0:=by
    change dotProduct (_-_) _=0;rw [sub_dotProduct,smul_dotProduct,show dotProduct a (pd i X y)=0 from h i hi,show dotProduct (N y) (pd i X y)=0 from c.self_of_nhds.2.2.2 i hi,smul_zero,sub_zero]
  obtain ⟨a₁,a₂,eq⟩:=normal_tangent_span c rank tan
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change dotProduct w w=0
  conv_lhs => rhs;rw [eq]
  simp only [dotProduct_add,dotProduct_smul,per 1 (by decide),per 2 (by decide),smul_zero,add_zero]

end
end Ericksen.Repeated
