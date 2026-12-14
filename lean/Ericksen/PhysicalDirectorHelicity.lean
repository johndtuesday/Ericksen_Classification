import Ericksen.DirectorAlignmentLaws
import Ericksen.MatchedPoleBalls
import Ericksen.OrbitPlaneTwist

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix
open scoped ContDiff

/-- Fixed simple spectrum in the original incompressible chart supplies a
smooth unit column and a balancing pressure for its actual dyadic projector. -/
theorem physical_director_pressure_data {d : V} (f : BasedFrame d) (inj : Function.Injective d) (i : Fin 3) :
    let e:=principalColumn f.axes i
    ContDiffAt ℝ 2 e f.point ∧ ((fun z=>dot (e z) (e z)) =ᶠ[𝓝 f.point] fun _=>1) ∧
    ∃ p,pressureBalances (Tilt.tensor e e) p f.point := by
  intro e
  have smooth (y : V) (hy : ∀ j k,ContDiffAt ℝ ∞ (fun z=>f.axes z j k) y) :
      ContDiffAt ℝ 2 e y := contDiffAt_pi.mpr fun j=>by
    simpa only [e,principalColumn_apply] using (hy j i).of_le (by decide : (2:WithTop ℕ∞)≤∞)
  refine ⟨smooth _ f.frame.self_of_nhds.2.2.2,?_,?_⟩
  · filter_upwards [f.frame] with y hy
    simpa [e,dot,principalColumn_apply,mul_apply] using congrArg (fun M : Mat=>M i i) hy.2.1
  · obtain ⟨p,_,N,op,mark,_,bal⟩:=Spectrum.frame_pressures f.chart f.inc d inj f.axes
      (f.frame.mono fun y hy=>⟨hy.2.1,hy.2.2.1⟩)
    have eq (z : V) : BlockStress.conjugate (f.axes z) (diagonal (basisVector i)) = Tilt.tensor e e z := by
      ext a b
      simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,Tilt.tensor,e,principalColumn_apply]
    refine ⟨p i,?_⟩
    filter_upwards [op.mem_nhds mark] with y hy
    simpa only [eq] using bal y hy i

/-- Actual matched positive simple-spectrum placements give co-rotation of
the unit principal column on a real neighborhood of the current mark. -/
theorem physical_director_corotation {d : V} (f : BasedFrame d) (s t : Generator 1)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (s.field y)=t.field (placed f.chart y))
    (i : Fin 3) : Tilt.dir t.field (principalColumn f.axes i) =ᶠ[𝓝 f.point]
      fun y=>t.rotation (principalColumn f.axes i y) := by
  let e:=principalColumn f.axes i
  let c:=Real.sqrt (d i)
  have scale : eigenFrame d f.axes i=c • e := by
    funext y j; simp [eigenFrame,e,principalColumn_apply,c,mul_comm]
  filter_upwards [physical_similarity_bracket_germ f s t pos inj push,f.frame] with z hr hz
  have de : DifferentiableAt ℝ e z:=differentiableAt_pi.mpr fun j=>by
    simpa only [e,principalColumn_apply] using (hz.2.2.2 j i).differentiableAt (by simp)
  have law:=hr i
  rw [scale,bracket,(similarity_field_derivative t z).fderiv,fderiv_const_smul' de] at law
  change (1:ℝ) • (c • e z)+t.rotation (c • e z)-c • Tilt.dir t.field e z=(1:ℝ) • (c • e z) at law
  rw [one_smul,map_smul] at law
  have equal : c • Tilt.dir t.field e z=c • t.rotation (e z) := by
    linear_combination (norm := module) -law
  exact (smul_right_injective _ (Real.sqrt_pos.mpr (pos i)).ne') equal

/-- For each actual principal label, both helicity equations and the aligned
resonance hold at the mark. No pressure, slope value or differential identity
is supplied independently of the matched physical placement. -/
theorem physical_director_alignment {d : V} (f : BasedFrame d) (s t : Generator 1)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (s.field y)=t.field (placed f.chart y))
    (i : Fin 3) :
    let x:=f.point; let e:=principalColumn f.axes i; let h:=directorHelicity e
    let k:=fun y=>dot (divergence (Tilt.tensor e e) y) (t.field y)
    along e h x= -2*vectorDiv e x*h x ∧ along t.field h x= -h x ∧
    (k =ᶠ[𝓝 x] fun _=>k x) ∧ ∀ K : ℝ,t.field x=K • e x →
      k x=K*vectorDiv e x ∧ (2*k x-1)*h x=0 := by
  intro x e h k
  obtain ⟨reg,unit,bal⟩:=physical_director_pressure_data f inj i
  have moves:=physical_director_corotation f s t pos inj push i
  exact ⟨director_own_line reg unit bal,director_similarity_helicity t reg moves,
    director_force_slope_constant t reg moves bal,fun K eq=>
    ⟨director_aligned_force e x _ K (reg.differentiableAt (by decide)) unit eq,
      director_alignment_resonance t K reg unit bal moves eq⟩⟩

/-- The same statements apply in the material ruler by constructing an
actual reciprocal incompressible chart at the original source mark. -/
theorem material_director_alignment {d : V} (f : BasedFrame d) (s t : Generator 1)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (s.field y)=t.field (placed f.chart y)) :
    ∃ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart ∧ g.point=f.chart.base.coords ∧
      ∀ i : Fin 3,let e:=principalColumn g.axes i; let h:=directorHelicity e; let x:=f.chart.base.coords
        let k:=fun y=>dot (divergence (Tilt.tensor e e) y) (s.field y)
        along e h x= -2*vectorDiv e x*h x ∧ along s.field h x= -h x ∧
        (k =ᶠ[𝓝 x] fun _=>k x) ∧ ∀ K : ℝ,s.field x=K • e x →
          k x=K*vectorDiv e x ∧ (2*k x-1)*h x=0 := by
  obtain ⟨g,ch,_,mark,_,_,matchG⟩:=reciprocal_physical_seed pos inj f s t push
  refine ⟨g,ch,mark,fun i=>?_⟩
  simpa only [mark] using physical_director_alignment g t s (fun i=>inv_pos.mpr (pos i))
    (fun _ _ eq=>inj (inv_injective eq)) matchG i

end
end Ericksen.Plane.Dilation
