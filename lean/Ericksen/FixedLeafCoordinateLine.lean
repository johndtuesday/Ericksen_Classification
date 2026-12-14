import Ericksen.SeparatedRulerRows
namespace Ericksen.OneTwist
open Filter Topology Metric Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Straight coordinate line through z. For i=1 or 2 its leaf label
is fixed for every value of the line parameter. -/
def fixedLeafLine (z : V) (i : Fin 3) (t : ℝ) : V := z+t • basisVector i

/-- The coordinate line fixes its origin, has the stated tangent,
and preserves the leaf label in either horizontal direction. -/
theorem fixed_leaf_line_calculus (z : V) (i : Fin 3) :
    fixedLeafLine z i 0=z ∧ (∀ t,HasDerivAt (fixedLeafLine z i) (basisVector i) t) ∧
    (i≠0 → ∀ t,fixedLeafLine z i t 0=z 0) := by
  refine ⟨by simp [fixedLeafLine],fun t=>?_,?_⟩
  · change HasDerivAt (fun s : ℝ=>z+s • basisVector i) (basisVector i) t
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const (basisVector i : V)).const_add z)
  · intro hi t;simp [fixedLeafLine,basisVector,hi,Ne.symm hi]

/-- Restricting a differentiable scalar to the coordinate line gives its
actual coordinate derivative at every differentiability point. -/
theorem fixed_leaf_line_derivative {b : V → ℝ} (z : V) (i : Fin 3) {t : ℝ}
    (db : DifferentiableAt ℝ b (fixedLeafLine z i t)) :
    HasDerivAt (b ∘ fixedLeafLine z i) (pd i b (fixedLeafLine z i t)) t :=
  db.hasFDerivAt.comp_hasDerivAt t ((fixed_leaf_line_calculus z i).2.1 t)

/-- A vanishing coordinate partial keeps the other log length constant
on a small interval of the chosen line through z. -/
theorem fixed_leaf_line_constant {a : V → ℝ} {z : V} (i : Fin 3)
    (sm : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ a y) (zero : pd i a =ᶠ[𝓝 z] fun _=>0) :
    (a ∘ fixedLeafLine z i) =ᶠ[𝓝 0] fun _=>a z := by
  let ray:=fixedLeafLine z i
  obtain ⟨pt,dr,_⟩:=fixed_leaf_line_calculus z i
  have lim : Tendsto ray (𝓝 0) (𝓝 z) := by simpa only [pt] using (dr 0).continuousAt.tendsto
  have near : ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt (a ∘ ray) 0 t := by
    filter_upwards [lim.eventually (sm.and zero)] with t h
    rw [←show pd i a (fixedLeafLine z i t)=0 from h.2];exact fixed_leaf_line_derivative z i h.1
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds 0 pr] with t ht
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (fun y hy=>(ball hy).differentiableAt.differentiableWithinAt) (fun y hy=>(ball hy).deriv) ht (mem_ball_self pr)
  simpa only [Function.comp_apply,ray,pt] using eq

/-- First and second derivatives of the physical length along a fixed
line, including the square of the first log derivative. -/
theorem fixed_leaf_length_jet {b : V → ℝ} {z : V} (i : Fin 3) (sb : ContDiffAt ℝ 2 b z) :
    let ray:=fixedLeafLine z i
    let L:=fun t=>Real.exp (b (ray t))
    DifferentiableAt ℝ L 0 ∧ DifferentiableAt ℝ (deriv L) 0 ∧
    (∀ᶠ t in 𝓝 0,deriv L t=L t*pd i b (ray t)) ∧
    deriv (deriv L) 0=Real.exp (b z)*(pd i (pd i b) z+(pd i b z)^2) := by
  intro ray L
  obtain ⟨pt,dr,_⟩:=fixed_leaf_line_calculus z i
  have lim : Tendsto ray (𝓝 0) (𝓝 z) := by simpa only [pt] using (dr 0).continuousAt.tendsto
  have first : ∀ᶠ t in 𝓝 0,HasDerivAt L (L t*pd i b (ray t)) t := by
    filter_upwards [lim.eventually (sb.eventually (by norm_num))] with t h
    exact (fixed_leaf_line_derivative z i (h.differentiableAt (by decide))).exp
  have eq:=first.mono fun _ h=>h.deriv
  have di : DifferentiableAt ℝ (pd i b) z:=((sb.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have sec:=first.self_of_nhds.mul (fixed_leaf_line_derivative (b:=pd i b) z i (t:=0) (by rwa [pt]))
  have sec' : HasDerivAt (deriv L) _ 0:=sec.congr_of_eventuallyEq eq
  refine ⟨first.self_of_nhds.differentiableAt,sec'.differentiableAt,eq,?_⟩
  rw [sec'.deriv];dsimp only [Function.comp_apply,L,ray];rw [pt];ring
end
end Ericksen.OneTwist
