import Ericksen.PhysicalAffinePoleLeaf
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- For the physical pencil at any simple pole, the raised metric variation
has two distinct eigenvalues and commutes with the actual shape operator.
The pole parameter can have either orientation. -/
theorem physical_pole_shape_spectrum {d : V} (inj : Function.Injective d) (L : Fin 3 → V → ℝ)
    {n i j : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j) {b : ℝ} (hb : b≠0) (z : V) :
    let gap:=fun k=>b*(d k-d n)
    let M:=fun k=>(netPoleLength L gap 0 k z)⁻¹*deriv (fun ε=>netPoleLength L gap ε k z) 0
    M i= -(gap i)⁻¹ ∧ M j= -(gap j)⁻¹ ∧ M i≠M j ∧
      Commute (diagonal (![M i,M j] : Fin 2→ℝ))
        (diagonal (![netShapeRate L n i z,netShapeRate L n j z] : Fin 2→ℝ)) := by
  intro gap M
  have hi : gap i≠0 := mul_ne_zero hb (sub_ne_zero.mpr (inj.ne ni.symm))
  have hj : gap j≠0 := mul_ne_zero hb (sub_ne_zero.mpr (inj.ne nj.symm))
  have diff : gap i≠gap j := by
    intro h
    exact ij (inj (sub_left_inj.mp (mul_left_cancel₀ hb h)))
  exact ⟨net_pole_metric_variation _ _ _ _ hi,net_pole_metric_variation _ _ _ _ hj,
    net_pole_shape_spectrum L gap i j n z hi hj diff⟩

/-- Start at the original based physical frame with all twists zero near its
mark. The constructed common principal chart has true flat leaf coordinates
with lapse as the first coordinate at each pole with a live incoming bend. -/
theorem physical_zero_twist_pole_charts {d : V} (f : BasedFrame d)
    (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (zero : ∀ᶠ y in 𝓝 f.point,∀ k,principalTwist f.axes k y=0) :
    ∃ F J L,physicalPrincipalNet f F J L ∧
      ∀ᶠ z in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ b : ℝ,b≠0 →
        netD L i (L n) z≠0 → netAffineLeafDevelopment L (fun m=> -b*d n+b*d m) n i j z := by
  obtain ⟨F,J,L,net⟩ := physical_normalized_net f pos inj zero
  exact ⟨F,J,L,net,physical_affine_pole_leaf pos inj net⟩

end
end Ericksen.OneTwist
