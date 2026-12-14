import Ericksen.IndependentScrewExclusion

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- The affine generator data of a source similarity consist of its dilation rate, spin and translation. The rate is shared between the two rulers. -/
def similarityCoordinates {a : ℝ} (D : Generator a) : ℝ × KillingData := (a,D.spin,D.translation)

/-- Subtracting the appropriate multiples of two similarities cancels their dilation rates and gives this Euclidean Killing field. -/
def rateCancelledKilling {a b : ℝ} (D : Generator a) (P : Generator b) : KillingData :=
  (a • P.spin-b • D.spin,a • P.translation-b • D.translation)

/-- Cartesian field identity for the rate-cancelling combination everywhere in the source development. -/
theorem rate_cancelled_field {a b : ℝ} (D : Generator a) (P : Generator b) (x : V) :
    (rateCancelledKilling D P).field x=a • P.field x-b • D.field x := by
  simp [rateCancelledKilling,KillingData.field,Generator.field,D.rotation_eq_cross,P.rotation_eq_cross,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_add,smul_smul,mul_comm]; abel

/-- Independent similarities, the first of nonzero rate, produce nonzero Killing data on cancelling the rate. -/
theorem rate_cancelled_ne_zero {a b : ℝ} (D : Generator a) (P : Generator b) (ha : a≠0)
    (indep : ∀ t : ℝ,similarityCoordinates P≠t • similarityCoordinates D) : rateCancelledKilling D P≠0 := by
  intro zero
  have spin : a • P.spin=b • D.spin := sub_eq_zero.mp (congrArg Prod.fst zero)
  have tra : a • P.translation=b • D.translation := sub_eq_zero.mp (congrArg Prod.snd zero)
  have res (x y : V) (eq : a • x=b • y) : x=(b/a) • y := by
    have h := congrArg (fun z : V=>a⁻¹ • z) eq
    simpa [smul_smul,ha,div_eq_mul_inv,mul_comm] using h
  exact indep (b/a) (Prod.ext (by change b=b/a*a; field_simp) (Prod.ext (res _ _ spin) (res _ _ tra)))

/-- The rate-cancelled pair matches on the same neighborhood as the two differentiable similarity actions. -/
theorem common_rate_cancelled_killing {d : V} (f : BasedFrame d) {a b : ℝ} (D E : Generator a) (P Q : Generator b)
    (one : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x))
    (two : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (P.field x)=Q.field (placed f.chart x)) :
    (rateCancelledKilling D P,rateCancelledKilling E Q)∈matchedKillingSpace f.chart := by
  change ∀ᶠ x in 𝓝 f.chart.base.coords,_
  filter_upwards [one,two] with x h j
  simp only [rate_cancelled_field,map_sub,map_smul,h,j]

/-- With the paper's positive simple spectrum and dimension bound, two linearly independent common Cartesian similarities force a zero principal twist at the mark. Both rates may vanish. -/
theorem two_common_similarities_lose_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) {a b : ℝ} (D E : Generator a) (P Q : Generator b)
    (one : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x))
    (two : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (P.field x)=Q.field (placed f.chart x))
    (indep : LinearIndependent ℝ ![similarityCoordinates D,similarityCoordinates P]) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  have branch {a b : ℝ} (D E : Generator a) (P Q : Generator b) (ha : a≠0)
      (h : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x))
      (j : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (P.field x)=Q.field (placed f.chart x))
      (li : LinearIndependent ℝ ![similarityCoordinates D,similarityCoordinates P]) : ∃ i,principalTwist f.axes i f.point=0 := by
    let s := rateCancelledKilling D P
    let t := rateCancelledKilling E Q
    have ns : similarityCoordinates D≠0 := fun e=>ha (congrArg Prod.fst e)
    have nz := rate_cancelled_ne_zero D P ha (fun t eq=>(LinearIndependent.pair_iff' ns).mp li t eq.symm)
    have hn : s.generator.spin≠0 ∨ s.generator.translation≠0 := by
      by_contra! z; exact nz (Prod.ext ((killingData_spin _).symm.trans z.1) z.2)
    have matched := common_rate_cancelled_killing f D E P Q h j
    apply proper_and_killing_lose_twist f pos inj bound D E ha s.generator t.generator hn h
    simpa only [s,t,forwardMatch,KillingData.generator_field] using matched
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      let p := (D.data,E.data)
      let q := (P.data,Q.data)
      have source : similarityCoordinates D≠0 := indep.ne_zero 0
      have ns : p.1≠0 := fun e=>source (Prod.ext rfl e)
      apply independent_killings_lose_twist f pos inj bound (p:=p) (q:=q) _ _ ns
      · intro t eq
        exact (LinearIndependent.pair_iff' source).mp indep t (Prod.ext (by simp [similarityCoordinates]) eq.symm)
      · change ∀ᶠ x in 𝓝 f.chart.base.coords,_
        simpa only [p,Generator.data_field] using one
      · change ∀ᶠ x in 𝓝 f.chart.base.coords,_
        simpa only [q,Generator.data_field] using two
    · have source : similarityCoordinates D≠0 := indep.ne_zero 0
      have nz : D.spin≠0 ∨ D.translation≠0 := by
        by_contra! z; exact source (Prod.ext rfl (Prod.ext z.1 z.2))
      exact proper_and_killing_lose_twist f pos inj bound P Q hb D E nz two one
  · exact branch D E P Q ha one two indep
end
end Ericksen.Plane.CylinderModes
