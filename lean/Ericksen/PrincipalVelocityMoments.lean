import Ericksen.FixedSpectrumPowerTheorem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- The ordered unit material ruler and its three physical derivative images have
the two prescribed diagonal Grams at the actual mark. -/
theorem marked_director_grams {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    let a:=materialColumns f f.point
    let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
    gram a (fun _=>1) ∧ gram (fun i=>F (a i)) d := by
  intro a F
  have gs:=(radius_ruler_mark f zero_lt_one pos inj).2.1
  have ga:=gs.2.2.1
  rw [columns_at_mark] at ga
  refine ⟨ga,?_⟩
  have col (i) : F (a i)=eigenFrame d f.axes i f.point:=by
    simpa only [a,F,columns_at_mark] using placed_material_column f 1 i
  simpa only [col] using (show gram (fun i=>eigenFrame d f.axes i f.point) d by simpa [radiusRulers,chartReading] using gs.2.1)

/-- Pairing a physical source direction against the actual right Cauchy–Green
tensor equals the Euclidean pairing of the two Cartesian derivative images. -/
theorem marked_strain_pairing {d : V} (f : BasedFrame d) (v w : V) :
    dotProduct v ((pullMetric (placed f.chart) f.chart.base.coords).mulVec w)=
      dotProduct (fderiv ℝ (placed f.chart) f.chart.base.coords v) (fderiv ℝ (placed f.chart) f.chart.base.coords w) := by
  have df : DifferentiableAt ℝ (placed f.chart) f.chart.base.coords:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  have read:=read_pull_metric df v w
  change _=dotProduct _ _ at read
  rw [←read]
  simp only [readTensor,dotProduct,mulVec,Finset.mul_sum];congr 1;ext i;congr 1;ext j;ring

/-- The measured components of C v are d_i times those of v, including
arbitrary signs and either orientation of the material ruler. -/
theorem marked_strain_components {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (v : V) (i : Fin 3) :
    let a:=materialColumns f f.point
    let C:=pullMetric (placed f.chart) f.chart.base.coords
    dotProduct (C.mulVec v) (a i)=d i*dotProduct v (a i) := by
  intro a C
  let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
  obtain ⟨ga,ge⟩:=marked_director_grams f pos inj
  let b:=fun j=>dotProduct v (a j)
  have expand : ∑ j,b j • a j=v:=by simpa [b,dotProduct,rulerCoords] using ruler_expansion (fun _=>1) a ga (by simp) v
  have image : F v=∑ j,b j • F (a j):=by conv_lhs => rw [←expand,map_sum];simp only [map_smul]
  rw [dotProduct_comm,marked_strain_pairing,dotProduct_comm]
  change dotProduct (F v) (F (a i))=d i*b i
  rw [image,mul_comm]
  simpa [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination ge b i

/-- The energy and squared strain error are respectively the first moment
of the measured stretches and the second moment about a specified stretch. -/
theorem marked_velocity_moments {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (v : V) (i : Fin 3) :
    let a:=materialColumns f f.point
    let b:=fun j=>dotProduct v (a j)
    let C:=pullMetric (placed f.chart) f.chart.base.coords
    let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
    dotProduct (F v) (F v)=∑ j,d j*(b j)^2 ∧
      readingLength (C.mulVec v-d i • v)^2=∑ j,(d j-d i)^2*(b j)^2 := by
  intro a b C F
  have ga:=(marked_director_grams f pos inj).1
  have exp : ∑ j,b j • a j=v:=by simpa [b,dotProduct,rulerCoords] using ruler_expansion (fun _=>1) a ga (by simp) v
  have comp (j) : dotProduct (C.mulVec v) (a j)=d j*b j:=marked_strain_components f pos inj v j
  constructor
  · rw [←marked_strain_pairing]
    change dotProduct v (C.mulVec v)=_
    conv_lhs => lhs;rw [←exp]
    simp only [Fin.sum_univ_three,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rw [dotProduct_comm (a 0),dotProduct_comm (a 1),dotProduct_comm (a 2),comp,comp,comp];ring
  · rw [readingLength_sq,←unit_ruler_square_sum a ga]
    apply Finset.sum_congr rfl;intro j _
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,comp]
    change (d j*b j-d i*b j)^2=_
    ring

/-- The squared projection of the physical velocity away from the specified
principal line equals its squared speed times the squared line sine. -/
theorem marked_transverse_speed {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (v : V) (pv : 0<readingLength v) (i : Fin 3) :
    let a:=materialColumns f f.point
    ∑ j∈Finset.univ.erase i,(dotProduct v (a j))^2=readingLength v^2*directorSine f v i^2 := by
  intro a
  let L:=readingLength v
  have uu : dotProduct (L⁻¹ • v) (L⁻¹ • v)=1:=by
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,←readingLength_sq];dsimp only [L];field_simp;ring
  obtain ⟨ga,_⟩:=marked_director_grams f pos inj
  have aa : dotProduct (a i) (a i)=1:=by simpa [dotProduct] using ga i i
  have sin : directorSine f v i^2=1-(L⁻¹*dotProduct v (a i))^2:=by
    unfold directorSine;rw [readingLength_sq,cross_dot_cross]
    change dotProduct (L⁻¹ • v) (L⁻¹ • v)*dotProduct (a i) (a i)-dotProduct (L⁻¹ • v) (a i)*dotProduct (a i) (L⁻¹ • v)=_
    rw [uu,aa,dotProduct_comm (a i),smul_dotProduct];simp [pow_two]
  have sum:=Finset.sum_erase_add (s:=Finset.univ) (fun j=>(dotProduct v (a j))^2) (Finset.mem_univ i)
  rw [unit_ruler_square_sum a ga,←readingLength_sq] at sum
  rw [sin]
  change _=L^2*_
  have id : L^2*(L⁻¹*dotProduct v (a i))^2=(dotProduct v (a i))^2:=by field_simp [show L≠0 from pv.ne']
  dsimp only [L] at *;nlinarith only [sum,id]

end
end Ericksen.Plane.Dilation
