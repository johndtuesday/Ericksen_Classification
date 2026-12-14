import Ericksen.TransportedRulingSeeds
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A based open chart for the specified physical normal and pressure, with
the spacing identities and simultaneous normal transport of every shape
kernel vector and its Euclidean length. -/
def normalRulingChart (n : V→V) (p : V→ℝ) (x : V) : Prop :=
  ∃ (X : PartialHomeomorph V V) (L : V→ℝ),X 0=x ∧ (0:V)∈X.source ∧ x∈X.target ∧
    ContDiffAt ℝ 3 X 0 ∧ ContDiffAt ℝ 3 X.symm x ∧ ContDiffAt ℝ 3 L 0 ∧
    normalChart X (n ∘ X) L 0 ∧ (∀ᶠ y in 𝓝 (0:V),Function.Injective (fderiv ℝ X y) ∧
      p (X y)+Real.log (L y)=0 ∧ clockSpacingAt X (n ∘ X) L y) ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:V)),∀ v : ℝ×ℝ,let y:=normalStep z.1 z.2
      (rulingShapeMap X (n ∘ X) z.2 v=0 ↔ rulingShapeMap X (n ∘ X) y v=0) ∧
      (rulingShapeMap X (n ∘ X) z.2 v=0 → dot (rulingLeafVector X v y) (rulingLeafVector X v y)=
        dot (rulingLeafVector X v z.2) (rulingLeafVector X v z.2))

/-- The matching normal chart with kernel and length transport is available
for the very director chosen in the physical construction. This conclusion
also holds on the planar locus. -/
theorem uniaxial_ruling_chart {n F : V→V} {p : V→ℝ} {x : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n x) (sf : ContDiffAt ℝ 3 F x)
    (g : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p x) : normalRulingChart n p x := by
  obtain ⟨_,X,L,base,_,sx,sl,ch,h⟩:=clock_leaf_spacing pos distinct sn sf g bal
  have rank:=h.mono fun _ a=>a.1
  have law:=h.mono fun _ a=>a.2.2.2
  obtain ⟨e,eq,src,tgt,inv⟩:=clock_chart_inverse sx rank.self_of_nhds
  have reg : ContDiffAt ℝ 2 (n ∘ X) 0 :=
    (show ContDiffAt ℝ 2 n (X 0) by rw [base];exact sn.of_le (by decide)).comp 0 (sx.of_le (by decide))
  have keep:=spacing_preserves_kernel_and_length (sx.of_le (by decide)) reg (sl.of_le (by decide)) ch rank law
  refine ⟨e,L,?_,src,base ▸ tgt,?_,base ▸ inv,sl,?_,?_,?_⟩
  · change (e : V→V) 0=x;rw [eq,base]
  · rwa [eq]
  · rwa [eq]
  · rw [eq];exact h.mono fun _ a=>⟨a.1,a.2.2⟩
  · rwa [eq]

end
end Ericksen.Repeated
