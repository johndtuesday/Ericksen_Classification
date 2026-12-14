import Ericksen.PhysicalProjectiveRank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility
open scoped ContDiff

/-- A rank-k linear map admits a transverse k-plane in its domain and
k continuous linear readings in its target whose composition is the identity. -/
theorem state_rank_splitting {m n k : ℕ} (D : Vec m →L[ℝ] Vec n)
    (rank : Module.finrank ℝ (LinearMap.range D.toLinearMap)=k) :
    ∃ (A : Vec k →L[ℝ] Vec m) (L : Vec n →L[ℝ] Vec k),∀ u,L (D (A u))=u := by
  let B := D.toLinearMap
  obtain ⟨e⟩ : Nonempty (Vec k ≃ₗ[ℝ] LinearMap.range B) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa [B] using rank.symm)
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  let A := (g.comp e.toLinearMap).toContinuousLinearMap
  have image (u : Vec k) : D (A u)=(e u).val :=
    congrArg Subtype.val (DFunLike.congr_fun hg (e u))
  have inj : Function.Injective (D.comp A) := by
    intro u v h
    apply e.injective
    exact Subtype.ext ((image u).symm.trans (h.trans (image v)))
  obtain ⟨p,left⟩ := (D.comp A).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨A,p.toContinuousLinearMap,fun u => DFunLike.congr_fun left u⟩

/-- A smooth rank-k germ contains a genuine graph parametrized by k linear
readings. A smooth section takes each nearby parameter to an actual source
point, with the marked point as its initial value. -/
theorem real_state_graph_section {m n k : ℕ} (F : Vec m → Vec n) (a : Vec m)
    (sm : ContDiffAt ℝ ∞ F a) (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F a).toLinearMap)=k) :
    ∃ (L : Vec n →L[ℝ] Vec k) (σ : Vec k → Vec m),
      σ (L (F a))=a ∧ ContDiffAt ℝ ∞ σ (L (F a)) ∧
      ∀ᶠ u in 𝓝 (L (F a)),L (F (σ u))=u := by
  obtain ⟨A,L,eq⟩ := state_rank_splitting _ rank
  let z := fun u : Vec k => a+A u
  have z0 : z 0=a := by simp [z]
  let g := fun u => L (F (z u))
  have zsm : ContDiff ℝ ∞ z := contDiff_const.add A.contDiff
  have gs : ContDiffAt ℝ ∞ g 0 := L.contDiff.contDiffAt.comp 0 ((z0.symm ▸ sm).comp 0 zsm.contDiffAt)
  have df : HasFDerivAt F (fderiv ℝ F a) (z 0) := z0.symm ▸ (sm.differentiableAt (by simp)).hasFDerivAt
  have dz : HasFDerivAt z A 0 := A.hasFDerivAt.const_add _
  have dg := L.hasFDerivAt.comp 0 (df.comp 0 dz)
  let idE := ContinuousLinearEquiv.refl ℝ (Vec k)
  have lin : L.comp ((fderiv ℝ F a).comp A)=idE.toContinuousLinearMap := ContinuousLinearMap.ext eq
  rw [lin] at dg
  have hd : HasFDerivAt g idE.toContinuousLinearMap 0 := dg
  have one : (1:WithTop ℕ∞)≤∞ := by simp
  let h := gs.localInverse hd one
  have h0 : h (g 0)=0 := gs.localInverse_apply_image hd one
  have hs : ContDiffAt ℝ ∞ h (g 0) := gs.to_localInverse hd one
  have right : ∀ᶠ u in 𝓝 (g 0),g (h u)=u := (gs.hasStrictFDerivAt' hd one).eventually_right_inverse
  have g0 : g 0=L (F a) := by simp [g,z0]
  refine ⟨L,z ∘ h,?_,?_,?_⟩
  · rw [←g0,Function.comp_apply,h0,z0]
  · rw [←g0]; exact zsm.contDiffAt.comp _ hs
  · rw [←g0]; exact right

/-- If a rank-k smooth real germ lies in a complex polynomial zero set,
that set's coordinate ring has transcendence degree at least k.
The ambient source may have more than k independent variables. -/
theorem real_state_image_dimension {m n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (F : Vec m → Vec n) (a : Vec m) (sm : ContDiffAt ℝ ∞ F a)
    (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F a).toLinearMap)=k)
    (van : ∀ᶠ z in 𝓝 a,∀ Q∈I,MvPolynomial.eval (fun i => (F z i : ℂ)) Q=0) :
    (k : Cardinal)≤Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
  obtain ⟨A,L,left⟩ := state_rank_splitting _ rank
  let z := fun u : Vec k => a+A u
  have z0 : z 0=a := by simp [z]
  have hs : HasStrictFDerivAt F (fderiv ℝ F a) (z 0) := z0.symm ▸ sm.hasStrictFDerivAt (by simp)
  have dz : HasStrictFDerivAt z A 0 := A.hasStrictFDerivAt.const_add _
  have inj : Function.Injective ((fderiv ℝ F a).comp A) := by
    intro u v e
    exact (left u).symm.trans ((congrArg L e).trans (left v))
  exact RealRank.dimension_of_injective_derivative I (F ∘ z) 0 _ (hs.comp _ dz) inj
    (dz.continuousAt.tendsto.eventually (z0.symm ▸ van))

end
end Ericksen.Plane
