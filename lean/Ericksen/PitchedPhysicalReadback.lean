import Ericksen.WholeAxialLineRigidity
import Ericksen.PitchedScrewPatchReduction

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior

/-- A scalar Cartesian observable on a posed open polar germ which depends
only on radius and angle has zero derivative along the posed physical axis. -/
theorem posed_axial_observable (g : Motion) {q : V} (pos : 0<q 0)
    (f : V → ℝ) (G : ℝ → ℝ → ℝ)
    (law : ∀ᶠ x in 𝓝 q,f (g.act (F3.source x))=G (x 0) (x 1)) :
    ∀ᶠ x in 𝓝 (g.act (F3.source q)),fderiv ℝ f x (g.Q.mulVec (basisVector 2))=0 := by
  have onto : map (g.act ∘ F3.source) (𝓝 q)=𝓝 (g.act (F3.source q)) := by
    rw [←Filter.map_map,F3.source_map_nhds _ pos,g.map_act]
  rw [←onto]
  change ∀ᶠ p in 𝓝 q,_
  filter_upwards [eventually_eventually_nhds.mpr law] with p near
  change fderiv ℝ f (g.act (F3.source p)) (g.Q.mulVec (basisVector 2))=0
  by_cases df : DifferentiableAt ℝ f (g.act (F3.source p))
  · let line := fun t : ℝ => p + t • basisVector 2
    have at0 : line 0=p := by simp [line]
    have dl : HasDerivAt line (basisVector 2) 0 := by
      simpa [line] using (((hasDerivAt_id' (0:ℝ)).smul_const (basisVector 2)).const_add p)
    have ct : Tendsto line (𝓝 0) (𝓝 p) := at0 ▸ dl.continuousAt
    have hline (t : ℝ) : g.act (F3.source (line t))=g.act (F3.source p)+t • g.Q.mulVec (basisVector 2) := by
      have eq : F3.source (line t)=F3.source p+t • basisVector 2 := by
        ext i; fin_cases i <;> simp [F3.source,cyl,line,basisVector]
      rw [eq,Motion.act,Motion.act,mulVec_add,mulVec_smul]; abel
    have same : (fun t : ℝ=>f (g.act (F3.source p)+t • g.Q.mulVec (basisVector 2))) =ᶠ[𝓝 0]
        fun _ => G (p 0) (p 1) := (ct.eventually near).mono fun t h => by
      dsimp only; rw [←hline]; simpa [line,basisVector] using h
    have axis := ((hasDerivAt_id' (0:ℝ)).smul_const (g.Q.mulVec (basisVector 2))).const_add (g.act (F3.source p))
    have base : g.act (F3.source p)+(0:ℝ) • g.Q.mulVec (basisVector 2)=g.act (F3.source p) := by simp
    exact ((base.symm ▸ df).hasFDerivAt.comp_hasDerivAt 0 axis).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq same) |> (by simpa using ·)
  · rw [fderiv_zero_of_not_differentiableAt df]; rfl

/-- A locally posed full strain readback from a state independent of axial
label above B gives the six unscaled Cartesian derivatives on an open patch.
The observation may depend explicitly on radius and longitude. -/
theorem pitched_readback_six_entries {E : Type*} {z : ℝ → ℝ → E} {B : ℝ} {val : ℝ → E}
    (tail : ∀ r≥B,∀ j : ℝ,z j r=val r) (c : Chart) (g : Motion) (q : V)
    (pos : 0<q 0) (far : B<q 0) (mark : g.act (F3.source q)=c.base.coords)
    (w : ℝ) (label : V → ℝ) (G : ℝ → ℝ → E → Mat)
    (read : ∀ᶠ p in 𝓝 q,pullMetric (placed c) (g.act (F3.source p))=G (p 0) (p 1) (z (label p) (p 0))) :
    ∀ᶠ x in 𝓝 c.base.coords,∀ i j : Fin 3,i≤j →
      fderiv ℝ (fun y=>pullMetric (placed c) y i j) x (w • g.Q.mulVec (basisVector 2))=0 := by
  have range := (continuousAt_apply (x:=q) (i:=(0:Fin 3))).eventually (lt_mem_nhds far)
  have each (i j : Fin 3) := posed_axial_observable g pos (fun y=>pullMetric (placed c) y i j)
    (fun r θ=>G r θ (val r) i j) ((read.and range).mono fun p h => by dsimp only; rw [h.1,tail _ (le_of_lt h.2)])
  rw [←mark]
  filter_upwards [(Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr (each i))] with x all
  intro i j _
  simp only [map_smul,all i j,smul_zero]

end
end Ericksen.Plane.CylinderModes
