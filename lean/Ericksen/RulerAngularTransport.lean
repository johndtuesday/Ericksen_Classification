import Ericksen.SpinNormReading

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

private def currentCol (j : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def bodyCol (j : Fin 3) : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- For a Cartesian solution of the ruler equations with both measured Gram
forms, a matched Killing pair gives every entry of the actual material spin
matrix in that ruler. The velocity coefficients are taken at the mark. -/
theorem ruler_spin_entries {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (T : V → RulerData) (x : V) (t s : Generator 0) (u : V)
    (reg : ContDiffAt ℝ 2 (inverseProjection ∘ T) x)
    (sys : ∀ᶠ z in 𝓝 x,spatialLaw (cartesianRate d) T z ∧
      gram (T z).2.1 d ∧ gram (T z).2.2.1 (fun _=>1))
    (push : ∀ᶠ z in 𝓝 x,fderiv ℝ (inverseProjection ∘ T) z (t.field z)=s.field (inverseProjection (T z)))
    (vel : t.field x=∑ i,u i • (T x).2.1 i) (j k : Fin 3) :
    ∑ i,u i*connectionForm (fun _=>1) i j k (brackets (T x).1)=
      dotProduct (s.rotation ((T x).2.2.1 j)) ((T x).2.2.1 k) := by
  let E i:=currentCol i ∘ T
  let A i:=bodyCol i ∘ T
  let F:=inverseProjection ∘ T
  have law:=sys.self_of_nhds.1
  have gram0:=sys.self_of_nhds.2
  have D:=derivative_of_spatialLaw law
  have col (i) : A i =ᶠ[𝓝 x] fun z=>fderiv ℝ F z (E i z) := by
    filter_upwards [sys] with z hz
    change _=fderiv ℝ (inverseProjection ∘ T) z ((T z).2.1 i)
    rw [(inverseProjection.hasFDerivAt.comp z (derivative_of_spatialLaw hz.1)).fderiv,
      ContinuousLinearMap.comp_apply,cartesianDifferential_director d (fun i=>(pos i).ne') _ hz.2.1]; rfl
  have move:=matched_moving_columns F x reg t s push d pos inj E A
    (fun i=>((currentCol i).hasFDerivAt.comp x D).differentiableAt)
    (fun i=>((bodyCol i).hasFDerivAt.comp x D).differentiableAt) (sys.mono fun _ h=>h.2) col
  have term (i) : dotProduct (fderiv ℝ (A j) x ((T x).2.1 i)) ((T x).2.2.1 k)=
      connectionForm (fun _=>1) i j k (brackets (T x).1) := by
    change dotProduct (fderiv ℝ (bodyCol j ∘ T) x ((T x).2.1 i)) _=_
    rw [((bodyCol j).hasFDerivAt.comp x D).fderiv,ContinuousLinearMap.comp_apply,
      cartesianDifferential_director d (fun i=>(pos i).ne') _ gram0.1,connectionForm_apply]
    change (∑ a,(∑ m,gamma (fun _=>1) (brackets (T x).1) i j m*(T x).2.2.1 m a)*(T x).2.2.1 k a)=_
    rw [dot_combination gram0.2,mul_one]
  change _=dotProduct (s.rotation (A j x)) ((T x).2.2.1 k)
  rw [←(move j).2,vel,map_sum]
  simp only [Fin.sum_univ_three,map_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,term]

end
end Ericksen.Plane
