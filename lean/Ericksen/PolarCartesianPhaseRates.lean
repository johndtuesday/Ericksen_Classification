import Ericksen.PolarAnnularPhaseRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent

/-- Recover Cartesian transverse components from log-coordinate covector
components at the physical log radius and angle. -/
def poleUndoLog (x b : P) : P := Real.exp (-(x 0)) •
  ![Real.cos (x 1)*b 0-Real.sin (x 1)*b 1,Real.sin (x 1)*b 0+Real.cos (x 1)*b 1]

/-- The inverse polar covector matrix recovers the physical components,
including an arbitrary scalar normalization. -/
theorem pole_undo_log (x v : P) (s : ℝ) : poleUndoLog x (s • poleLogCovector x v)=s • v := by
  ext i;fin_cases i <;>
    simp [poleUndoLog,poleLogCovector,(Ericksen.Phase.planar_deriv 1 0 x).2,planarColumn,basisVector,dotProduct,
      Fin.sum_univ_two,Real.exp_neg] <;> field_simp <;>
    first | linear_combination s*v 0*Real.exp (x 0)*Real.sin_sq_add_cos_sq (x 1)
          | linear_combination s*v 1*Real.exp (x 0)*Real.sin_sq_add_cos_sq (x 1)

/-- On any bounded lifted coordinate ball the unwrapping matrix preserves
uniform jets of each fixed order. Its constants may depend on that ball. -/
theorem pole_undo_log_jets {I : Type} {f : I→P→P} {p : P} {R : ℝ} {j : ℕ} (h : UniformJets j (ball p R) f) :
    UniformJets j (ball p R) (fun n x=>poleUndoLog x (f n x)) := by
  have val : UniformValues (ball p R) (fun (_ : ℕ) (x : P)=>x):=by
    refine ⟨‖p‖+|R|,by positivity,?_⟩;intro n x hx
    have z:=norm_add_le (x-p) p;rw [sub_add_cancel] at z
    rw [mem_ball,dist_eq_norm] at hx;linarith [le_abs_self R]
  have fixed (a : P→ℝ) (sm : ContDiff ℝ ∞ a) : UniformJets j (ball p R) (fun (_ : I) x=>a x):=
    (jets_of_bounded_state isOpen_ball val (fun _ _ _=>contDiffAt_id) (fun _=>ContinuousLinearMap.id ℝ P) contDiff_const
      (fun _ x _=>hasFDerivAt_id x) j a sm).reindex (fun _=>0)
  have coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : P=>x i):=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2=>ℝ) i).contDiff
  have ex:=fixed (fun x=>Real.exp (-(x 0))) (Real.contDiff_exp.comp (coord 0).neg)
  have co:=fixed (fun x=>Real.cos (x 1)) (Real.contDiff_cos.comp (coord 1))
  have si:=fixed (fun x=>Real.sin (x 1)) (Real.contDiff_sin.comp (coord 1))
  have u:=h.map isOpen_ball (ContinuousLinearMap.proj 0)
  have v:=h.map isOpen_ball (ContinuousLinearMap.proj 1)
  apply UniformJets.pi isOpen_ball;intro i;fin_cases i
  · exact ex.mul isOpen_ball ((co.mul isOpen_ball u).sub isOpen_ball (si.mul isOpen_ball v))
  · exact ex.mul isOpen_ball ((si.mul isOpen_ball u).add isOpen_ball (co.mul isOpen_ball v))

/-- All fixed orders of the radius-normalized actual Cartesian components
are uniformly bounded in log coordinates on the same annular patch. -/
theorem pole_cartesian_annular_jets {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) (p : P) (R : ℝ) (J : ℕ) (j : ℕ)
    (jets : UniformJets j (ball p R) (fun n x=>(δ (n+J))⁻¹ • poleDevelopedPhase g (δ (n+J)) (h (n+J)) (k (n+J)) x)) :
    UniformJets j (ball p R) (fun n x=>(δ (n+J))⁻¹ • poleDevelopedCartesian g
      (poleZoomLabel (δ (n+J)) (h (n+J)) (k (n+J)) (sliceMap x))) :=
  (pole_undo_log_jets jets).congrOn isOpen_ball fun _ x _=>pole_undo_log x _ _

end
end Ericksen.Plane.Dilation
