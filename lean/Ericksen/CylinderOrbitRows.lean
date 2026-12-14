import Ericksen.OrbitLaurent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Integrate a zero scalar derivative on a smaller interval about the mark. -/
theorem scalar_constant {f : ℝ → ℝ} {o : ℝ} (h : ∀ᶠ r in 𝓝 o,HasDerivAt f 0 r) :
    f =ᶠ[𝓝 o] fun _ => f o := by
  obtain ⟨δ,hδ,B⟩ := Metric.mem_nhds_iff.mp h
  have base : o ∈ Metric.ball o δ := Metric.mem_ball_self hδ
  apply Filter.mem_of_superset (Metric.ball_mem_nhds o hδ)
  intro x hx
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball o δ).isPreconnected
    (fun r hr => (B hr).differentiableAt.differentiableWithinAt) (fun r hr => (B hr).deriv) hx base

/-- Integrate the measured constant angular and axial force components on
an off-axis radial interval. No boundary value at the axis enters. -/
theorem cylindrical_force_primitives (U V : ℝ → ℝ) {o P Q : ℝ} (ho : o≠0)
    (law : ∀ᶠ r in 𝓝 o,DifferentiableAt ℝ U r ∧ DifferentiableAt ℝ V r ∧
      r*deriv U r+2*U r=P ∧ deriv V r+V r/r=Q) :
    ∃ b d : ℝ,∀ᶠ r in 𝓝 o,U r=P/2+b/r^2 ∧ V r=Q/2*r+d/r := by
  let F := fun r => r^2*(U r-P/2)
  let G := fun r => r*V r-Q/2*r^2
  have fd : ∀ᶠ r in 𝓝 o,HasDerivAt F 0 r ∧ HasDerivAt G 0 r := by
    filter_upwards [law,isOpen_ne.mem_nhds ho] with r h nz
    have a := ((hasDerivAt_id r).pow 2).mul (h.1.hasDerivAt.sub_const (P/2))
    have b := ((hasDerivAt_id r).mul h.2.1.hasDerivAt).sub (((hasDerivAt_id r).pow 2).const_mul (Q/2))
    have hv := h.2.2.2
    field_simp [nz] at hv
    constructor
    · convert a using 1; dsimp [F]; ring_nf; linear_combination -r*h.2.2.1
    · convert b using 1; dsimp [G]; ring_nf; nlinarith only [hv]
  refine ⟨F o,G o,?_⟩
  filter_upwards [scalar_constant (fd.mono fun _ h => h.1),scalar_constant (fd.mono fun _ h => h.2),
    isOpen_ne.mem_nhds ho] with r hf hg nr
  change r^2*(U r-P/2)=F o at hf
  change r*V r-Q/2*r^2=G o at hg
  constructor
  · field_simp [nr]; linear_combination 2*hf
  · field_simp [nr]; linear_combination 2*hg

/-- Symmetric physical components in the order radial, angular, axial. -/
def symTensor (rr rθ rz θθ θz zz : ℝ) : Tensor :=
  !![rr,rθ,rz; rθ,θθ,θz; rz,θz,zz]

def squaredReading (H : Tensor) : ℝ := ∑ i : Fin 3 × Fin 3,(H i.1 i.2)^2

/-- Coefficient comparison for a physical cylindrical tensor. The orbit Gram
entries before orthonormalization are affine in radius squared. The trace and
the two force primitives determine the other components. -/
theorem cylindrical_rows_constant (H : ℝ → Tensor) {o S L : ℝ} (ho : o≠0)
    (a b c d e f u U v V : ℝ)
    (shape : ∀ᶠ r in 𝓝 o,let A := (a+b*r^2)/r^2; let M := (c+d*r^2)/r; let D := e+f*r^2
      H r=symTensor (L-A-D) (u+U/r^2) (v*r+V/r) A M D)
    (fixed : ∀ᶠ r in 𝓝 o,squaredReading (H r)=S) :
    H =ᶠ[𝓝 o] fun _ => symTensor (L-b-e) u 0 b 0 e := by
  let A := symTensor (-a) U 0 a 0 0
  let B := symTensor 0 0 V 0 c 0
  let C := symTensor (L-b-e) u 0 b 0 e
  let D := symTensor 0 0 v 0 d 0
  let E := symTensor (-f) 0 0 0 0 f
  have entries : ∀ᶠ r in 𝓝 o,∀ i j,H r i j = laurentRow (A i j) (B i j) (C i j) (D i j) (E i j) r := by
    filter_upwards [shape,isOpen_ne.mem_nhds ho] with r h nz
    intro i j; rw [h]
    fin_cases i <;> fin_cases j <;> simp [symTensor,A,B,C,D,E,laurentRow] <;> field_simp [nz] <;> ring
  let read := fun (M : Tensor) (i : Fin 3 × Fin 3) => M i.1 i.2
  have sum : ∀ᶠ r in 𝓝 o,∑ i,(laurentRow (read A i) (read B i) (read C i) (read D i) (read E i) r)^2=S := by
    filter_upwards [entries,fixed] with r h eq
    simpa only [squaredReading,h,read] using eq
  have vanish := laurent_modes_vanish (read A) (read B) (read C) (read D) (read E) ho sum
  filter_upwards [entries] with r h
  ext i j; rw [h]
  obtain ⟨ha,hb,hd,he⟩ := vanish (i,j)
  change A i j=0 at ha; change B i j=0 at hb; change D i j=0 at hd; change E i j=0 at he
  simp [ha,hb,hd,he,laurentRow,C]

/-- Combine the cylindrical force ODEs and the physical orbit block.
The axial cross-terms vanish on a neighborhood of the actual radius. -/
theorem cylindrical_orbit_rigidity (H : ℝ → Tensor) (U V : ℝ → ℝ) (o L S P Q a b c d e f : ℝ) (ho : 0<o)
    (shape : ∀ᶠ r in 𝓝 o,let A := (a+b*r^2)/r^2; let M := (c+d*r^2)/r; let D := e+f*r^2
      H r=symTensor (L-A-D) (U r) (V r) A M D)
    (force : ∀ᶠ r in 𝓝 o,DifferentiableAt ℝ U r ∧ DifferentiableAt ℝ V r ∧
      r*deriv U r+2*U r=P ∧ deriv V r+V r/r=Q)
    (fixed : ∀ᶠ r in 𝓝 o,squaredReading (H r)=S) :
    H =ᶠ[𝓝 o] fun _ => symTensor (L-b-e) (P/2) 0 b 0 e := by
  obtain ⟨u,v,pr⟩ := cylindrical_force_primitives U V ho.ne' force
  apply cylindrical_rows_constant H ho.ne' a b c d e f (P/2) u (Q/2) v _ fixed
  filter_upwards [shape,pr] with r h hp
  simpa only [hp.1,hp.2] using h

end
end Ericksen.OrbitPair
