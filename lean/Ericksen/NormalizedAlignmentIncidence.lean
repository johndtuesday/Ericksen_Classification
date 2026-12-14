import Ericksen.AlignmentMotionIncidence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- At unit speed the square of the sine to the i-th measured line is one minus
the square of the signed i-th material component. -/
theorem unit_director_sine_square {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {u : V} (unit : readingLength u=1) (i : Fin 3) :
    directorSine f u i ^ 2=1-(dotProduct u (materialColumns f f.point i))^2 := by
  have gr:=(radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  rw [columns_at_mark] at gr
  have uu : dotProduct u u=1:=by rw [←readingLength_sq,unit];norm_num
  have aa : dotProduct (materialColumns f f.point i) (materialColumns f f.point i)=1:=by simpa [dotProduct] using gr i i
  unfold directorSine
  rw [unit,inv_one,one_smul,readingLength_sq]
  simp only [cross_dot_cross,uu,aa,one_mul,pow_two,dotProduct_comm (materialColumns f f.point i) u]

/-- Each normalized bounded-rate physical mark enters the exact 21-coordinate
incidence with its original state and signed velocity. Its line sines are recovered
from these coordinates. -/
theorem normalized_physical_incidence {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (b : readingLength (brackets f.state)=1) (unit : readingLength (Y.field f.chart.base.coords)=1) (rate : |k|≤1) :
    let u:=Y.field f.chart.base.coords
    let v:=fun i=>dotProduct u (materialColumns f f.point i)
    (f.state,Fin.snoc v k)∈stateKernelSet d ∧ u=∑ i,v i • materialColumns f f.point i ∧
      ∀ i,directorSine f u i^2=1-(v i)^2 := by
  intro u v
  let A:=materialColumns f f.point
  have gr:=(radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  rw [columns_at_mark] at gr
  have vel : u=∑ i,v i • A i:=by
    simpa [v,A,rulerCoords,dotProduct] using (ruler_expansion (fun _=>1) A gr (by simp) u).symm
  obtain ⟨_,m,_,_,sys⟩:=f.system pos inj
  have state:=(sys.state_mem_scaled m)
  have lengths {n} (x : Vec n) (h : readingLength x=1) : squareSum x=1:=by
    have sq:=readingLength_sq x
    rw [h,one_pow] at sq
    simpa only [squareSum,pow_two,dotProduct] using sq.symm
  refine ⟨⟨state,lengths _ b,?_,?_,physical_similarity_motion_rows f pos inj Y D v law vel⟩,vel,unit_director_sine_square f pos inj unit⟩
  · simp only [Fin.snoc_castSucc,squareSum]
    change (∑ i,(dotProduct u (A i))^2)=1
    rw [unit_ruler_square_sum A gr,←readingLength_sq,show readingLength u=1 from unit,one_pow]
  · simpa only [show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last] using rate

/-- Over a normalized compatible state for which a frame with that exact state is
available, every specified incidence vector is realized by a matched pair at unit
material speed. No dimension bound, rank regularity, or generic-vector choice. -/
theorem prescribed_normalized_incidence {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s : Vec 17} {v : V} {k : ℝ} (inc : (s,Fin.snoc v k)∈stateKernelSet d)
    (f : BasedFrame d) (rep : f.state=s) :
    ∃ Y D : Generator k,
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) ∧
      Y.field f.chart.base.coords=∑ i,v i • materialColumns f f.point i ∧
      readingLength (Y.field f.chart.base.coords)=1 ∧
      (∀ i,directorSine f (Y.field f.chart.base.coords) i ^ 2=1-(v i)^2) ∧
      (similarityHS Y+similarityHS D=0 → ∃ i,(v i)^2=1) := by
  subst s
  obtain ⟨_,b,unit,rate,ker⟩:=inc
  obtain ⟨Y,D,vel,law⟩:=(physical_motion_rows_iff f pos inj v k).mp ker
  let A:=materialColumns f f.point
  have gr:=(radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  rw [columns_at_mark] at gr
  have coeff (i) : dotProduct (Y.field f.chart.base.coords) (A i)=v i:=by
    rw [vel]
    simpa [dotProduct,Finset.sum_apply,A] using dot_combination gr v i
  have speed : readingLength (Y.field f.chart.base.coords)=1:=by
    have sq:=readingLength_sq (Y.field f.chart.base.coords)
    rw [←unit_ruler_square_sum A gr] at sq
    simp only [coeff] at sq
    simp only [Fin.snoc_castSucc,squareSum] at unit
    rw [unit] at sq
    nlinarith [show 0≤readingLength (Y.field f.chart.base.coords) from Real.sqrt_nonneg _]
  have angle (i) : directorSine f (Y.field f.chart.base.coords) i ^ 2=1-(v i)^2:=by
    rw [unit_director_sine_square f pos inj speed,←coeff i]
  refine ⟨Y,D,law,vel,speed,angle,?_⟩
  intro zero
  have nz : brackets f.state≠0:=by intro z; simp [z,squareSum] at b
  have ny : Y.field f.chart.base.coords≠0:=by intro z;simp [z,readingLength] at speed
  obtain ⟨i,hi⟩:=physical_alignment_zero_set f pos inj Y D law nz ny zero
  exact ⟨i,by have h:=angle i; rw [hi] at h; linarith⟩

end
end Ericksen.Plane.Dilation
