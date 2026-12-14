import Ericksen.FiniteSimilarityCharts

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At a marked physical chart, pairing a derivative image with the image of a principal
director multiplies the original pairing by the corresponding squared stretch. -/
theorem marked_image_director_pair {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (v : V) (j : Fin 3) :
    let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
    let a:=materialColumns f f.point j
    dot (F v) (F a)=d j*dot v a := by
  intro F a
  change dotProduct (F v) (F a)=_
  rw [dotProduct_comm,←marked_strain_pairing,dotProduct_comm]
  exact marked_strain_components f pos inj v j

/-- For two physical charts with rotation-intertwined Cartesian derivatives, each ordered
material director transforms by the source rotation up to an independent unit sign.
This uses simple spectrum and the actual derivative Grams on both sides. -/
theorem rotated_material_line {d : V} (f h : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g k : Generator 0) (t : ℝ)
    (law : ∀ v,fderiv ℝ (placed h.chart) h.chart.base.coords (linearPart g t v)=
      linearPart k t (fderiv ℝ (placed f.chart) f.chart.base.coords v)) (i : Fin 3) :
    ∃ σ : ℝ,|σ|=1 ∧ materialColumns h h.point i=σ • linearPart g t (materialColumns f f.point i) := by
  let a:=materialColumns f f.point
  let b:=materialColumns h h.point i
  let R:=linearPart g t
  let v:=linearPart g (-t) b
  have rb : R v=b:=by change linearPart g t (linearPart g (-t) b)=b;rw [←rotation_add,add_neg_cancel,rotation_zero]
  let c:=fun j=>dot v (a j)
  have orth (j) (ne : j≠i) : c j=0:=by
    let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
    let H:=fderiv ℝ (placed h.chart) h.chart.base.coords
    have orig : dot (F v) (F (a j))=d j*c j:=marked_image_director_pair f pos inj v j
    have dest : dot (H (R (a j))) (H b)=d i*dot (R (a j)) b:=marked_image_director_pair h pos inj (R (a j)) i
    rw [←rb,show H (R v)=_ from law v,show H (R (a j))=_ from law (a j),dot_preserved] at dest
    have pairing : dot (R (a j)) (R v)=c j:=by rw [dot_preserved];exact dotProduct_comm ..
    rw [pairing,show dot (F (a j)) (F v)=dot (F v) (F (a j)) from dotProduct_comm ..,orig] at dest
    exact (mul_eq_zero.mp (show (d j-d i)*c j=0 by linarith only [dest])).resolve_left (sub_ne_zero.mpr (inj.ne ne))
  have exp : ∑ j,c j • a j=v:=by
    simpa [c,dot,dotProduct,rulerCoords] using ruler_expansion (fun _=>1) a (marked_director_grams f pos inj).1 (by simp) v
  have one : c i • a i=v:=by
    rw [←exp,Finset.sum_eq_single i]
    · intro j _ ne;rw [orth j ne,zero_smul]
    · simp
  have line : b=c i • R (a i):=by rw [←map_smul,one,rb]
  have aa : dot (a i) (a i)=1:=by simpa [a,dot] using (marked_director_grams f pos inj).1 i i
  have bb : dot b b=1:=by simpa [b,dot] using (marked_director_grams h pos inj).1 i i
  have unit : |c i|=1:=by
    rw [line] at bb
    change dotProduct (_ • _) (_ • _)=1 at bb
    rw [smul_dotProduct,dotProduct_smul] at bb
    change c i*(c i*dot (R (a i)) (R (a i)))=1 at bb
    rw [dot_preserved,aa,mul_one] at bb
    nlinarith [sq_abs (c i),abs_nonneg (c i)]
  exact ⟨c i,unit,line⟩

/-- A finite rotation fixes every vector in its infinitesimal kernel, at either sign of time. -/
theorem spin_kernel_fixed (Y : Generator 1) (n : V) (axis : Y.rotation n=0) (t : ℝ) :
    linearPart (sphereRotation 0 Y.spin) t n=n := by
  let g:=sphereRotation 0 Y.spin
  have zero : g.rotation n=0:=by
    rw [g.rotation_eq_cross]
    change crossProduct (KillingData.generator _).spin n=0
    rw [killingData_spin,←Y.rotation_eq_cross,axis]
  have d (r : ℝ) : HasDerivAt (fun s=>linearPart g s n) 0 r:=by
    simpa only [rotation_commutes_spin,zero,map_zero] using rotate_time g r n
  simpa only [rotation_zero] using is_const_of_deriv_eq_zero (fun r=>(d r).differentiableAt) (fun r=>(d r).deriv) t 0

/-- Euclidean length is preserved by the spin flow. In the coordinate sup norm its
operator norm is bounded by three, uniformly for all real times. -/
theorem rotation_sup_bound (g : Generator 0) (t : ℝ) (v : V) : ‖linearPart g t v‖≤3*‖v‖ := by
  have len : readingLength (linearPart g t v)=readingLength v:=by
    change Real.sqrt (dot (linearPart g t v) (linearPart g t v))=Real.sqrt (dot v v)
    rw [dot_preserved]
  exact (sup_norm_le_readingLength _).trans (len ▸ physical_length_le_three_norm v)

end
end Ericksen.Plane.Dilation
