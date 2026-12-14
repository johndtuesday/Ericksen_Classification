import Ericksen.RuledGramEvolution
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- The rank-one frame induces a normal chart in the ruled coordinates. -/
theorem ruled_normal_chart {Y : V→V} {e : Fin 3→V→V} {H : V→ℝ} {z : V}
    (g : ∀ᶠ y in 𝓝 z,gram (fun i=>e i (Y y)) (fun _=>1) ∧ 0<H y ∧ pd 0 Y y=H y • e 2 (Y y) ∧
      pd 1 Y y=e 0 (Y y) ∧ dot (e 2 (Y y)) (pd 2 Y y)=0) : normalChart Y (e 2 ∘ Y) H z := by
  filter_upwards [g] with y h
  refine ⟨h.2.1,h.1 2 2,h.2.2.1,?_⟩
  intro i hi;fin_cases i
  · contradiction
  · change dot (e 2 (Y y)) (pd 1 Y y)=0; rw [h.2.2.2.1];exact h.1 2 0
  · exact h.2.2.2.2

/-- The transverse column is free to shear along the ruling; its diagonal
shape component still equals the signed principal curvature, including
when that curvature takes the value zero at the evaluation point. -/
theorem ruled_principal_trace {Y : V→V} {e : Fin 3→V→V} {k : ℝ} {y : V}
    (dy : DifferentiableAt ℝ Y y) (dn : DifferentiableAt ℝ (e 2) (Y y)) (inj : Function.Injective (fderiv ℝ Y y))
    (fr : gram (fun i=>e i (Y y)) (fun _=>1)) (r : pd 1 Y y=e 0 (Y y)) (tan : dot (e 2 (Y y)) (pd 2 Y y)=0)
    (ker : Tilt.dir (e 0) (e 2) (Y y)=0) (curv : Tilt.dir (e 1) (e 2) (Y y)=k • e 1 (Y y)) :
    0<ruledGram Y y ∧ shapeColumn Y (e 2 ∘ Y) 1 y 1+shapeColumn Y (e 2 ∘ Y) 2 y 2=k := by
  let T:=pd 2 Y y
  let a:=dot T (e 0 (Y y));let b:=dot T (e 1 (Y y))
  have dec : T=a • e 0 (Y y)+b • e 1 (Y y):=by
    have orth : dot T (e 2 (Y y))=0:=(dotProduct_comm ..).trans tan
    simpa only [orth,zero_smul,add_zero] using ruling_frame_expansion fr T
  have read (i : Fin 3) : pd i (e 2 ∘ Y) y=fderiv ℝ (e 2) (Y y) (pd i Y y):=by unfold pd;rw [fderiv_comp y dn dy];rfl
  have one : pd 1 (e 2 ∘ Y) y=0:=by rw [read,r];exact ker
  have two : pd 2 (e 2 ∘ Y) y=k • pd 2 Y y-(k*a) • pd 1 Y y:=by
    rw [read,r];change fderiv ℝ (e 2) (Y y) T=k • T-_
    rw [dec,map_add,map_smul,map_smul,show fderiv ℝ (e 2) (Y y) (e 0 (Y y))=0 from ker,
      show fderiv ℝ (e 2) (Y y) (e 1 (Y y))=_ from curv,smul_zero,zero_add,smul_add,smul_smul,smul_smul,smul_smul,mul_comm b k]
    abel
  have col : shapeColumn Y (e 2 ∘ Y) 2 y=k • basisVector 2-(k*a) • basisVector 1:=
    (normal_immersion_invertible inj).inverse_apply_eq.mpr (by rw [map_sub,map_smul,map_smul];exact two)
  obtain ⟨nz,sq⟩:=ruled_transverse_area fr inj r tan
  refine ⟨?_,?_⟩
  · have sym : metricEntry Y 1 2 y=metricEntry Y 2 1 y:=dotProduct_comm (pd 1 Y y) (pd 2 Y y)
    have eq : b^2=ruledGram Y y:=by unfold ruledGram;rw [sym,←pow_two];exact sq
    rw [←eq];exact sq_pos_of_ne_zero nz
  · rw [col,show shapeColumn Y (e 2 ∘ Y) 1 y=0 by unfold shapeColumn;rw [one,map_zero]]
    simp [basisVector]

/-- Normal-clock expansion of the actual positive area in rank-one ruled coordinates. -/
theorem ruled_area_clock_rate :
  ∀ (Y : V→V) (e : Fin 3→V→V) (H k : V→ℝ),ContDiffAt ℝ 2 Y 0 →
    Function.Injective (fderiv ℝ Y 0) → ContDiffAt ℝ 1 H 0 →
    (∀ i,ContDiffAt ℝ 1 (e i) (Y 0)) →
    (∀ᶠ y in 𝓝 (0:V),gram (fun i=>e i (Y y)) (fun _=>1) ∧ 0<H y ∧
      pd 0 Y y=H y • e 2 (Y y) ∧ pd 1 Y y=e 0 (Y y) ∧ dot (e 2 (Y y)) (pd 2 Y y)=0 ∧
      Tilt.dir (e 0) (e 2) (Y y)=0 ∧ Tilt.dir (e 1) (e 2) (Y y)=k (Y y) • e 1 (Y y)) →
    ∀ᶠ y in 𝓝 (0:V),pd 0 (Real.log ∘ ruledLeafArea Y) y=H y*k (Y y) := by
  intro Y e H k sy rank sh se germ
  have ch:=ruled_normal_chart (germ.mono fun y h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  filter_upwards [germ,eventually_eventually_nhds.mpr ch,sy.eventually (by decide),sh.eventually (by decide),
    sy.continuousAt.tendsto.eventually ((se 2).eventually (by decide)),clock_chart_immersion (sy.of_le (by decide)) rank] with y h nc ry rh rn inj
  have dn:=rn.differentiableAt (by decide)
  have ⟨pos,tr⟩:=ruled_principal_trace (ry.differentiableAt (by decide)) dn inj h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  exact (ruled_area_clock_trace ry (dn.comp y (ry.differentiableAt (by decide))) (rh.differentiableAt (by decide)) nc inj pos).2.trans (congrArg (H y*·) tr)

end
end Ericksen.Repeated
