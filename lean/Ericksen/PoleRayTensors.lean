import Ericksen.PoleSlopeCurvature
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Simultaneous ray equations for the measured velocity, lowered shape,
and first pencil variation, on one radius-slope rectangle containing the
actual mark. The powers are respectively one, minus one, and zero. -/
theorem pole_joint_tensor_profiles {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let q:=K p
    let D:=fun k : Fin 2=>properMaterialVelocity n h K k.succ
    let B:=poleShapeEntry L t n i j K
    let M:=poleVariationEntry L t i j K
    ∃ a b l u : ℝ,0<a ∧ q 1∈Ioo a b ∧ q 2/q 1∈Ioo l u ∧
      ∀ r∈Ioo a b,∀ ξ∈Ioo l u,let z : V:= ![q 0,r,r*ξ]
        (∀ k,D k z=r*poleSlopeProfile q (q 1)⁻¹ (D k) ξ) ∧
        (∀ k m,B k m z=poleSlopeProfile q (q 1) (B k m) ξ/r) ∧
        ∀ k m,M k m z=poleSlopeProfile q 1 (M k m) ξ := by
  intro q D B M
  let ι := Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
  let F : ι → V → ℝ:=Sum.elim D (Sum.elim (fun km=>B km.1 km.2) (fun km=>M km.1 km.2))
  let degree : ι → ℝ:=Sum.elim (fun _=>1) (Sum.elim (fun _=> -1) (fun _=>0))
  have weight (k : ι) : poleEulerAt (F k) (degree k) q := by
    rcases k with k|⟨k,m⟩|⟨k,m⟩
    · have v:=centered_pole_velocity_euler phys chart (Fin.succ_ne_zero k)
      exact ⟨v.1,v.2.mono fun _ h=>by simpa only [one_mul,F,degree,Sum.elim_inl,D] using h⟩
    · exact (pole_tensor_weights phys chart k m).1
    · exact (pole_tensor_weights phys chart k m).2
  have pos : 0<q 1:=chart.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds.1
  obtain ⟨a,b,l,u,pa,hr,hs,all⟩:=pole_common_ray_profiles pos (fun k=>(weight k).1) (fun k=>(weight k).2)
  refine ⟨a,b,l,u,pa,hr,hs,?_⟩
  intro r hR ξ hξ z
  refine ⟨fun k=>?_,fun k m=>?_,fun k m=>?_⟩
  · simpa [F,degree,poleSlopeProfile,poleSlopePoint,div_eq_inv_mul] using all (.inl k) r hR ξ hξ
  · have eq:=all (.inr (.inl (k,m))) r hR ξ hξ
    simpa [F,degree,poleSlopeProfile,poleSlopePoint,Real.rpow_neg_one,div_eq_inv_mul,mul_comm] using eq
  · simpa [F,degree,poleSlopeProfile,poleSlopePoint] using all (.inr (.inr (k,m))) r hR ξ hξ

end
end Ericksen.OneTwist
