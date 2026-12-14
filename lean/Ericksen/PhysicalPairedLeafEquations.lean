import Ericksen.PairedLeafShapeReadings
import Ericksen.FrozenPairShearWeights
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
  Ericksen.Frame Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The physical common chart of Lemma D.1 supplies both developments,
the two mixed-shape readings, both Codazzi separations, (D.1), the mixed
evolution laws, and (D.2) in both directions. The inverse development
uses reciprocal spatial eigenvalues in the order normal, x, y. -/
theorem physical_paired_leaf_equations {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0) :
    ∃ (F J : Chart) (u v P Q : V → ℝ),physicalLeafPair f F J u v P Q ∧
      ∀ᶠ y in 𝓝 F.base.coords,
        pairedShapeAt F J u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧
        pairedGaussCodazziAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧
        pairedEvolutionAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y := by
  obtain ⟨F,J,u,v,P,Q,pair⟩:=developed_principal_leaf_pair f pos inj normal
  have law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y := by
    filter_upwards [pair.2.2.2] with y h
    obtain ⟨u',v',p',q',xp,yq,_,_,met⟩:=h
    exact ⟨u',v',p',q',xp,yq,met⟩
  have h1:=inv_pos.mpr (pos 1)
  have h2:=inv_pos.mpr (pos 2)
  have h3:=inv_pos.mpr (pos 0)
  have ne : (d 1)⁻¹≠(d 2)⁻¹:=fun eq=>(by decide : (1:Fin 3)≠2) (inj (inv_injective eq))
  exact ⟨F,J,u,v,P,Q,pair,(developed_pair_shapes pair.2.1 h3 ne law).and
    ((developed_pair_gauss_codazzi pair.2.1 h1 h2 h3 ne law).and (developed_pair_evolution pair.2.1 h1 h2 h3 law))⟩
end
end Ericksen.OneTwist
