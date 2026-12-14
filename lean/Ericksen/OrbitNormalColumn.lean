import Ericksen.PhysicalPlaneCylinderActions

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- A vector perpendicular to both independent orbit velocities is a
multiple of their area normal, with coefficient read by the dot product. -/
theorem orbit_normal_projection {a b v : V} (nz : crossProduct a b≠0)
    (pa : dot v a=0) (pb : dot v b=0) :
    v=(dot v (crossProduct a b)/dot (crossProduct a b) (crossProduct a b)) • crossProduct a b := by
  let n:=crossProduct a b
  have ker : crossProduct n v=0:=by
    rw [←cross_anticomm v n,show n=crossProduct a b from rfl,orbit_cross_triple,pb,pa,zero_smul,zero_smul,sub_self,neg_zero]
  obtain ⟨k,h⟩ : ∃ k : ℝ,v=k • n:=by
    by_contra! bad
    have li : LinearIndependent ℝ ![n,v] := (LinearIndependent.pair_iff' (show n≠0 from nz)).2 (fun k e=>bad k e.symm)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr li) ker
  have nn : dot n n≠0:=fun e=>nz (dotProduct_self_eq_zero.mp e)
  have coeff : dot v n/dot n n=k:=by rw [h];change dotProduct (k • n) n/dot n n=k;rw [smul_dotProduct];exact mul_div_cancel_right₀ _ nn
  change v=(dot v n/dot n n) • n
  rw [coeff,h]

/-- Unit determinant and the two vanishing mixed metric entries determine the
third Cartesian derivative column of an orbit map from its two tangential ones. -/
theorem normal_column_from_area {f : V→V} {y a b : V} (vol : (jac f y).det=1)
    (nz : crossProduct (fderiv ℝ f y a) (fderiv ℝ f y b)≠0)
    (p : dot (fderiv ℝ f y (crossProduct a b)) (fderiv ℝ f y a)=0)
    (q : dot (fderiv ℝ f y (crossProduct a b)) (fderiv ℝ f y b)=0) :
    let n:=crossProduct a b;let m:=crossProduct (fderiv ℝ f y a) (fderiv ℝ f y b)
    fderiv ℝ f y n=(dot n n/dot m m) • m := by
  have h:=Ericksen.OrbitPair.triple_volume (jac f y) (crossProduct a b) a b
  simp only [mat_action,vol,one_mul] at h
  simpa only [h] using orbit_normal_projection nz p q

/-- The measured normal is an eigenvector of the actual inverse ruler with
the reciprocal normal stretch. Hence both physical normal–tangent metric
entries vanish, for any tangent vector on the same neighborhood. -/
theorem physical_spectral_normal_orthogonal {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V} (patch : simpleNormalSpectralBalance u d P p q z)
    (phy : spectralInverseRuler c u d P z) :
    ∀ᶠ y in 𝓝 z,∀ v : V,dot v (increasingLevelNormal u y)=0 →
      dot (fderiv ℝ (inverseCoord c) y (increasingLevelNormal u y)) (fderiv ℝ (inverseCoord c) y v)=0 := by
  obtain ⟨_,_,unit⟩:=regular_gradient_normalization patch.1 patch.2.1
  filter_upwards [patch.2.2.2,phy.2.2,unit,c.openTarget.mem_nhds phy.1] with y data ruler un hy v tan
  let n:=increasingLevelNormal u y
  let G:=Real.sqrt (dot (invariantGradient u y) (invariantGradient u y))
  have pos : 0<G:=un.1
  have grad : invariantGradient u y=G • n:=un.2.1
  have col (i : Fin 3) : (P i y).mulVec n=if i=0 then n else 0 := by
    have h:=data.2.2.2.2.2.1 i
    rw [grad,mulVec_smul] at h
    split_ifs at h ⊢ with eq
    · exact (smul_right_injective _ pos.ne') h
    · exact (smul_eq_zero.mp h).resolve_left pos.ne'
  have matrix : (pullMetric (inverseCoord c) y).mulVec n=(d 0 (u y))⁻¹ • n:=by
    rw [ruler.2,Fin.sum_univ_three,add_mulVec,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,smul_mulVec_assoc,col,col,col]
    simp (config:={decide:=true})
  have df : DifferentiableAt ℝ (inverseCoord c) y:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by decide)
  rw [show dot (fderiv ℝ (inverseCoord c) y (increasingLevelNormal u y)) (fderiv ℝ (inverseCoord c) y v)=dot (fderiv ℝ (inverseCoord c) y v) (fderiv ℝ (inverseCoord c) y n) from dotProduct_comm ..]
  change dot (fderiv ℝ (inverseCoord c) y v) (fderiv ℝ (inverseCoord c) y n)=0
  rw [←pull_metric_reading df v n,matrix]
  change dotProduct v (_ • n)=0
  rw [dotProduct_smul,show dotProduct v n=0 from tan,smul_zero]
end
end Ericksen.Variable
