import Ericksen.SaddleCircleIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
open scoped ComplexConjugate
local notation "D" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- A real two-by-two matrix of negative determinant has a negative and
a positive real eigenvalue, each with a nonzero real eigenvector. -/
theorem planar_saddle_eigenvectors (L : M) (det : L.det<0) :
    ∃ a b : ℝ,a<0 ∧ 0<b ∧ (∃ u : D,u≠0 ∧ L.mulVec u=a • u) ∧
      ∃ v : D,v≠0 ∧ L.mulVec v=b • v := by
  let s:=Real.sqrt (L.trace^2-4*L.det)
  have sq : s^2=L.trace^2-4*L.det:=Real.sq_sqrt (by nlinarith [sq_nonneg L.trace])
  have hs : 0≤s:=Real.sqrt_nonneg _
  have lt : |L.trace|<s:=by
    apply (sq_lt_sq₀ (abs_nonneg _) hs).mp;rw [sq_abs,sq];linarith only [det]
  have left : -s<L.trace:=by linarith only [abs_lt.mp lt |>.1]
  have right : L.trace<s:=(abs_lt.mp lt).2
  have eig (c : ℝ) (root : c^2-L.trace*c+L.det=0) : ∃ u : D,u≠0 ∧ L.mulVec u=c • u := by
    let A:=L-c • (1:M)
    have singular : A.det=0:=by
      simp [A,det_fin_two,sub_apply,one_apply,smul_apply]
      simp [trace,Fin.sum_univ_two,det_fin_two] at root
      linarith only [root]
    have fail : ¬Function.Injective A.mulVec:=by
      rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,singular];simp
    obtain ⟨v,w,same,ne⟩:=Function.not_injective_iff.mp fail
    refine ⟨v-w,sub_ne_zero.mpr ne,?_⟩
    have z : A.mulVec (v-w)=0:=by rw [mulVec_sub,same,sub_self]
    simpa [A,sub_mulVec,smul_mulVec_assoc,sub_eq_zero] using z
  refine ⟨(L.trace-s)/2,(L.trace+s)/2,by linarith only [right],by linarith only [left],eig _ ?_,eig _ ?_⟩ <;>
    nlinarith only [sq]

/-- A differentiable zero with negative Jacobian determinant is isolated
and has index minus one on every sufficiently small positive circle.
Continuity of the field is only needed on a neighborhood of the zero. -/
theorem planar_saddle_local_index {X : D → D} (p : D) (L : M) (zero : X p=0)
    (dx : HasFDerivAt X L.mulVecLin.toContinuousLinearMap p) (det : L.det<0)
    (continuous : ∀ᶠ y in 𝓝 p,ContinuousAt X y) :
    let F:=planarComplexField X p
    ∃ R : ℝ,0<R ∧ (∀ z : ℂ,‖z‖<R → (F z=0 ↔ z=0)) ∧
      ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>F (circleMap 0 r t)) (-1) := by
  intro F
  let β:=(planarComplexParts L).2
  have nb : β≠0:=norm_pos_iff.mp ((norm_nonneg _).trans_lt (planar_orientation_margin L det))
  obtain ⟨R,posR,near⟩:=planar_reflection_disk p L zero dx det
  have reg : ∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt F z:=by
    have ct : Continuous (fun z : ℂ=>planarComplexCoord.symm z+p):=planarComplexCoord.symm.continuous.add continuous_const
    have tend : Tendsto (fun z : ℂ=>planarComplexCoord.symm z+p) (𝓝 0) (𝓝 p):=by simpa using (ct.continuousAt (x:=0)).tendsto
    filter_upwards [tend.eventually continuous] with z cz
    change ContinuousAt (planarComplexCoord ∘ X ∘ (fun v : ℂ=>planarComplexCoord.symm v+p)) z
    exact planarComplexCoord.continuousAt.comp (cz.comp (f:=fun v : ℂ=>planarComplexCoord.symm v+p) ct.continuousAt)
  obtain ⟨S,posS,cs⟩:=Metric.mem_nhds_iff.mp reg
  refine ⟨min R S,lt_min posR posS,?_,?_⟩
  · intro z small
    constructor
    · intro bad
      by_cases nz : z=0
      · exact nz
      · have h:=near z (norm_pos_iff.mpr nz) (lt_min_iff.mp small).1
        change ‖F z-_‖<_ at h;simp [bad] at h
    · rintro rfl;simp [F,planarComplexField,zero]
  · intro r hr small
    apply reflected_circle_index (β:=β) hr nb
    · apply continuous_iff_continuousAt.mpr;intro t
      apply (cs (show circleMap 0 r t∈Metric.ball (0:ℂ) S by
        simpa [Metric.mem_ball,abs_of_pos hr] using (lt_min_iff.mp small).2)).comp
      exact (continuous_circleMap 0 r).continuousAt
    · exact fun t=>congrArg F (periodic_circleMap 0 r t)
    · intro t;apply near <;> simp [abs_of_pos hr,hr,(lt_min_iff.mp small).1]

/-- The analytic transport germ gives negative determinant, an isolated
zero and its actual local winding at an arbitrary marked point of a planar chart. -/
theorem analytic_helicity_local_index {X : D → D} {H b : D → ℝ} (p : D) (L : M)
    (lin : fderiv ℝ X p=L.mulVecLin.toContinuousLinearMap) (reg : AnalyticAt ℝ X p)
    (zero : X p=0) (ana : AnalyticAt ℝ H p) (active : ¬ (∀ᶠ z in 𝓝 p,H z=0))
    (db : DifferentiableAt ℝ b p) (tr : L.trace<0) (positive : 0<b p)
    (law : ∀ᶠ z in 𝓝 p,fderiv ℝ H z (X z)=b z*H z) :
    L.det<0 ∧ ∃ R : ℝ,0<R ∧
      (∀ z : ℂ,‖z‖<R → (planarComplexField X p z=0 ↔ z=0)) ∧
      ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>planarComplexField X p (circleMap 0 r t)) (-1) := by
  let T:=fun z : D=>z+p
  have tp : T 0=p:=zero_add _
  have dr (z : D) : HasFDerivAt T (ContinuousLinearMap.id ℝ D) z:=(hasFDerivAt_id z).add_const p
  have ct : Tendsto T (𝓝 0) (𝓝 p):=tp ▸ (dr 0).continuousAt
  have trans : AnalyticAt ℝ T 0:=analyticAt_id.add analyticAt_const
  have rg : AnalyticAt ℝ (X ∘ T) 0:=(tp.symm ▸ reg : AnalyticAt ℝ X (T 0)).comp trans
  have hA : AnalyticAt ℝ (H ∘ T) 0:=(tp.symm ▸ ana : AnalyticAt ℝ H (T 0)).comp trans
  have dd : DifferentiableAt ℝ (b ∘ T) 0:=(tp.symm ▸ db : DifferentiableAt ℝ b (T 0)).comp 0 (dr 0).differentiableAt
  have back : Tendsto (fun z : D=>z-p) (𝓝 p) (𝓝 0):=by simpa using ((continuous_id.sub (continuous_const (y:=p))).continuousAt (x:=p)).tendsto
  have nz : ¬ (∀ᶠ z in 𝓝 0,(H ∘ T) z=0):=fun bad=>active (by simpa [Function.comp_def,T] using back.eventually bad)
  have linear : fderiv ℝ (X ∘ T) 0=L.mulVecLin.toContinuousLinearMap:=by
    rw [fderiv_comp 0 (tp.symm ▸ reg.differentiableAt) (dr 0).differentiableAt,(dr 0).fderiv,tp,lin,ContinuousLinearMap.comp_id]
  have eq : ∀ᶠ z in 𝓝 0,fderiv ℝ (H ∘ T) z ((X ∘ T) z)=(b ∘ T) z*(H ∘ T) z:=by
    filter_upwards [ct.eventually law,ct.eventually ana.eventually_analyticAt] with z hz az
    rw [fderiv_comp z az.differentiableAt (dr z).differentiableAt,(dr z).fderiv,ContinuousLinearMap.comp_id];exact hz
  have det:=analytic_helicity_saddle L linear rg (by simpa [Function.comp_def,tp] using zero) hA nz dd tr (by simpa [Function.comp_def,tp] using positive) eq
  exact ⟨det,planar_saddle_local_index p L zero (lin ▸ reg.differentiableAt.hasFDerivAt) det
    (reg.eventually_analyticAt.mono fun _ h=>h.continuousAt)⟩

end
end Ericksen.Plane.Dilation
