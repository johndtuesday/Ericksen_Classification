import Ericksen.NormalDevelopedMetric
import Ericksen.NormalShapeEvolution
import Ericksen.NormalSpacingProfile
namespace Ericksen.Repeated
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- All three normal-spacing identities on one neighborhood, using a single physical
normal parametrization and an ambient flat uniaxial development. The pressure is
the actual projector pressure. The mixed shape entries are computed from DX and Dn. -/
theorem normal_leaf_spacing {X F n : V → V} {p L : V → ℝ} {z : V} {t : ℝ} (pos : 0<t) (distinct : t≠1)
    (sx : ContDiffAt ℝ 3 X z) (sf : ContDiffAt ℝ 3 F (X z)) (sn : ContDiffAt ℝ 2 n (X z))
    (sl : ContDiffAt ℝ 2 L z) (metric : ∀ᶠ x in 𝓝 (X z),pullMetric F x=1+(t^2-1) • vecMulVec (n x) (n x))
    (cx : normalChart X (n ∘ X) L z) (imm : ∀ᶠ y in 𝓝 z,Function.Injective (fderiv ℝ X y))
    (bal : pressureBalances (Tilt.tensor n n) p (X z)) :
    ∃ P : ℝ → ℝ, ∀ᶠ y in 𝓝 z,
      (∃ W : V, dot W (pd 0 X y)=0 ∧ (∀ i : Fin 3,i≠0 → dot W (pd i X y)=pd i L y) ∧
        ∀ i j : Fin 3,i≠0 → j≠0 → pd i (pd j L) y=dot W (pd i (pd j X) y)) ∧
      (∀ i a : Fin 3,i≠0 → a≠0 → pd 0 (shapeEntry X (n ∘ X) i a) y =
        -L y*(shapeEntry X (n ∘ X) i 1 y*shapeEntry X (n ∘ X) 1 a y+
              shapeEntry X (n ∘ X) i 2 y*shapeEntry X (n ∘ X) 2 a y)) ∧
      p (X y)+Real.log (L y)=P (y 0) ∧ HasDerivAt P
        (pd 0 (Real.log ∘ L) y+L y*(shapeColumn X (n ∘ X) 1 y 1+shapeColumn X (n ∘ X) 2 y 2)) (y 0) := by
  have g:=paired_gram_from_normal_chart pos sx sf metric cx imm
  have sh:=sf.comp z sx
  have x2:=sx.of_le (by decide : (2:WithTop ℕ∞)≤3)
  have sN:=sn.comp z x2
  obtain ⟨_,M,_,sM,_,ch,gr⟩:=paired_coordinate_normals pos sx sh sl g
  obtain ⟨P,hp⟩:=normal_spacing_profile x2 sn sl cx imm bal
  refine ⟨P,?_⟩
  filter_upwards [sx.eventually (by decide),sh.eventually (by decide),sN.eventually (by decide),
    sM.eventually (by decide),sl.eventually (by decide),eventually_eventually_nhds.mpr cx,
    eventually_eventually_nhds.mpr ch,eventually_eventually_nhds.mpr gr,eventually_eventually_nhds.mpr g,hp] with y x h n m l c d gram met pressure
  refine ⟨normal_lapse_hessian pos distinct x h l met,?_,pressure⟩
  have dx:=x.of_le (by decide : (2:WithTop ℕ∞)≤3)
  have dh:=h.of_le (by decide : (2:WithTop ℕ∞)≤3)
  intro i a hi ha
  apply mixed_shape_riccati dx n (l.differentiableAt (by decide)) c (met.mono fun _ b=>b.2.1) _ hi ha
  intro j k hj hk
  exact (paired_lapse_evolution pos distinct dx dh n m l c d gram met.self_of_nhds.2.1 met.self_of_nhds.2.2.1 hj hk).2

end
end Ericksen.Repeated
