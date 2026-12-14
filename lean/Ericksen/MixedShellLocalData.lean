import Ericksen.MixedShellEstimates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At a physical mark the source of the mixed shell equation is determined
by its measured forward force reading and the trace of its ordered spectrum.
The two centers are the specified fixed points. -/
theorem marked_mixed_shell_source {d} (f : BasedFrame d) (Y D : Generator 1) (q p : V)
    (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    shellPoissonGerm (fun y=>dot (placed f.chart y-p) (placed f.chart y-p)) Y q f.chart.base.coords
      (2*((materialSlopePair f Y D).1+(diagonal d).trace)) := by
  obtain ⟨p',q',P,cq,cp,bal,source⟩:=forward_physical_shell f Y D pure push
  obtain ⟨_,_,uq,_⟩:=Y.unique_center one_ne_zero
  obtain ⟨_,_,up,_⟩:=D.unique_center one_ne_zero
  rw [(uq q' cq).trans (uq q cen).symm,(up p' cp).trans (up p dp).symm] at source
  rw [(pressure_reads_force bal).self_of_nhds.2 (Y.field f.chart.base.coords)] at source
  exact source

/-- Squared distance along a smooth physical chart has a jointly C³ shell
profile, including mixed derivatives in the lifted angular coordinates. -/
theorem marked_mixed_shell_regular {d} (f : BasedFrame d) (p q : V) (U : Mat) (r : ℝ) (z : ℝ × ℝ)
    (base : f.chart.base.coords=shellPoint q U r z.1 z.2) :
    ContDiffAt ℝ 3 (Function.uncurry (shellProfile (fun y=>dot (placed f.chart y-p) (placed f.chart y-p)) q U r)) z := by
  have dir : ContDiff ℝ 3 (fun w : ℝ × ℝ=>polarDirections w.1 w.2 0) := by
    apply contDiff_pi.mpr;intro i;fin_cases i <;> simp [polarDirections]
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact Real.contDiff_cos.comp contDiff_fst
  have sh : ContDiff ℝ 3 (fun w : ℝ × ℝ=>shellPoint q U r w.1 w.2) := by
    simpa only [shellPoint,Cartesian.linear_apply,Function.comp_def] using
      (contDiff_const.add (((Cartesian.linear U).contDiff.comp dir).const_smul r) :
        ContDiff ℝ 3 (fun w : ℝ × ℝ=>q+r • Cartesian.linear U (polarDirections w.1 w.2 0)))
  have reg : ContDiffAt ℝ 3 (placed f.chart) f.chart.base.coords :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  rw [base] at reg
  have localG := (reg.comp z sh.contDiffAt).sub (g:=fun _=>p) contDiffAt_const
  apply contDiffAt_const.mul
  exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp localG i).mul (contDiffAt_pi.mp localG i)

/-- Agreement on an open angular germ identifies the meridional and
longitudinal derivatives and the full second-order shell operator. -/
theorem mixed_shell_germ_rows {a b : ℝ → ℝ → ℝ} {s t : ℝ}
    (germ : Function.uncurry a =ᶠ[𝓝 (s,t)] Function.uncurry b) (ω : ℝ) :
    a s t=b s t ∧ deriv (fun u=>a u t) s=deriv (fun u=>b u t) s ∧
      deriv (a s) t=deriv (b s) t ∧ shellOperator ω a s t=shellOperator ω b s t := by
  have lat : (fun u=>a u t) =ᶠ[𝓝 s] fun u=>b u t :=
    (continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually germ
  have lon : a s =ᶠ[𝓝 t] b s :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto).eventually germ
  refine ⟨germ.self_of_nhds,lat.deriv_eq,lon.deriv_eq,?_⟩
  simp only [shellOperator,lat.deriv_eq,lat.deriv.deriv_eq,lon.deriv_eq,lon.deriv.deriv_eq,lon.self_of_nhds]

end
end Ericksen.Plane.Dilation
