import Ericksen.OutwardMeridianCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A single analytic time-and-initial-state map represents the germs of all
one-dimensional ODE solutions based near o. -/
theorem analytic_axial_endpoint {F : E → E} (lift : AnalyticArcLift F) (o : E) :
    ∃ L : ℝ×E → E,AnalyticAt ℝ L (0,o) ∧ ∀ᶠ a in 𝓝 o,∀ f : ℝ → E,f 0=a →
      (∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt f (F (f t)) t) →
      (fun t => L (t,a)) =ᶠ[𝓝 0] f := by
  let G := fun (i : Fin 3) (x : E) => if i=0 then F x else 0
  have lifts (i) : AnalyticArcLift (G i) := by
    by_cases e : i=0
    · simpa only [G,if_pos e] using lift
    · simpa only [G,if_neg e] using (AnalyticArcLift.const (0:E))
  obtain ⟨H,δ,hd,patch⟩ := analytic_endpoint_patch G lifts o
  let e : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVector 0)
  let L := fun p : ℝ×E => H (e p.1,p.2)
  have h0 := (patch.self_of_nhds.1 _ (mem_ball_self hd))
  refine ⟨L,h0.comp_of_eq (((e.analyticAt _).comp analyticAt_fst).prod analyticAt_snd) (by simp),?_⟩
  filter_upwards [patch] with a ha f base law
  let π : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g := f ∘ π
  have sol : ∀ᶠ y in 𝓝 (0:V),spatialLaw G g y := by
    filter_upwards [(π.continuous.tendsto' 0 0 (map_zero _)).eventually law] with y q
    have df := q.hasFDerivAt.comp y π.hasFDerivAt
    refine ⟨df.differentiableAt,fun i => ?_⟩
    rw [df.fderiv]
    by_cases eq : i=0 <;> simp [G,g,π,basisVector,eq,Ne.symm,ContinuousLinearMap.comp_apply]
  have eq := ha.2 g (by simpa [g] using base) sol
  filter_upwards [(e.continuous.tendsto' 0 0 (map_zero _)).eventually eq] with t ht
  simpa [L,g,e,π,basisVector] using ht

/-- Every polynomial in the measured variables acts analytically on entire continuous arcs. -/
theorem polynomial_arc_scalar {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) :
    Nonempty (AnalyticArcLift (fun x : ι → ℝ => MvPolynomial.eval x p)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (show Nonempty (AnalyticArcLift (fun _ : ι → ℝ => r)) from ⟨.const r⟩)
  | add p q ih jh => simpa using (show Nonempty _ from ⟨ih.some.add jh.some⟩)
  | mul_X p i ih => simpa using (show Nonempty _ from ⟨ih.some.mul (.linear (ContinuousLinearMap.proj i))⟩)

/-- The analytic arc lift of an entire polynomial vector field on the twenty entries. -/
theorem polynomial_arc_velocity (P : AugmentedIndex → MvPolynomial AugmentedIndex ℝ) :
    Nonempty (AnalyticArcLift (polynomialVelocity P)) := by
  let sumMap : (Vec 17 × V) →L[ℝ] (AugmentedIndex → ℝ) := ContinuousLinearMap.pi fun i =>
    Sum.elim (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) i
  let left := AnalyticArcLift.pi fun i : Fin 17 => (polynomial_arc_scalar (P (.inl i))).some
  let right := AnalyticArcLift.pi fun i : Fin 3 => (polynomial_arc_scalar (P (.inr i))).some
  have id : (fun x => sumMap ((fun i => MvPolynomial.eval x (P (.inl i))),
      (fun i => MvPolynomial.eval x (P (.inr i)))))=polynomialVelocity P := by
    funext x i; cases i <;> rfl
  exact id ▸ ⟨(AnalyticArcLift.linear sumMap).comp (left.pair right)⟩

/-- An analytic trace in radius produces a *joint* analytic scaled patch.
Only the actual first axial derivative is needed on the positive side.
At a stationary limiting state the analytic patch is constant on r=0 as a germ. -/
theorem scaled_patch_of_analytic_trace {F : E → E} (lift : AnalyticArcLift F) {o : E} (fixed : F o=0)
    {z : ℝ → ℝ → E} {j : ℝ} {g : ℝ → E} (reg : AnalyticAt ℝ g 0) (mark : g 0=o)
    (central : z j =ᶠ[𝓝[>] 0] g)
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • F (z i r)) i) :
    ∃ P : ℝ×ℝ → E,AnalyticAt ℝ P 0 ∧ (∀ᶠ s in 𝓝 (0:ℝ),P (0,s)=o) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ s in 𝓝 (0:ℝ),P (r,s)=z (j+r*s) r := by
  obtain ⟨L,an,germs⟩ := analytic_axial_endpoint lift o
  let P := fun p : ℝ×ℝ => L (p.2,g p.1)
  have aP : AnalyticAt ℝ P 0 := an.comp_of_eq (f:=fun p : ℝ×ℝ => (p.2,g p.1)) (analyticAt_snd.prod (reg.comp (f:=Prod.fst) analyticAt_fst)) (by simp [mark])
  have edge := germs.self_of_nhds (fun _ => o) rfl (Eventually.of_forall fun t => by simpa only [fixed] using hasDerivAt_const t o)
  refine ⟨P,aP,by simpa [P,mark] using edge,?_⟩
  have near := (reg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).eventually (mark.symm ▸ germs)
  filter_upwards [near,central,ax,self_mem_nhdsWithin] with r hr base law pr
  apply hr (fun s => z (j+r*s) r) (by simpa using base)
  apply Eventually.of_forall; intro s
  simpa only [Function.comp_def,id_eq,mul_one,smul_smul,mul_inv_cancel₀ (show 0<r from pr).ne',one_smul] using
    (law (j+r*s)).scomp s (((hasDerivAt_id s).const_mul r).const_add j)

end
end Ericksen.Plane.CylinderModes
