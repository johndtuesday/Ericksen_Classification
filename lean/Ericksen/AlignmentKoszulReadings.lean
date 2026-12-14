import Ericksen.NormalizedAlignmentIncidence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior MvPolynomial
open scoped ContDiff

/-- The two measured Cartesian rulers have the two Koszul connections of the paper.
Both use the same nine signed brackets, including at nonregular state points. -/
theorem physical_dual_koszul {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (i j : Fin 3) :
    let E:=eigenFrame d f.axes
    fderiv ℝ (E j) f.point (E i f.point)=∑ m,gamma d (brackets f.state) i j m • E m f.point ∧
    fderiv ℝ (fun z=>materialColumns f z j) f.point (E i f.point)=
      ∑ m,gamma (fun _=>1) (brackets f.state) i j m • materialColumns f f.point m := by
  intro E
  obtain ⟨P,mark,sub,sp,h⟩:=f.system pos inj
  have gr (z) (hz : z∈P):=chart_grams f.chart d pos f.axes (sub hz) (sp z hz).1 (sp z hz).2
  have br (z) (hz : z∈P):=measured_brackets E d (fun i=>(pos i).ne') z (gr z hz).1
  have beq : brackets f.state=measured E d f.point:=by
    funext j;simp [brackets,BasedFrame.state,state17,state15,into17,into15,E]
  rw [beq]
  refine ⟨cartesian_connection h.op E _ d (fun i=>(pos i).ne') h.he br (fun z hz=>(gr z hz).1) _ mark i j,?_⟩
  let ψ:=inverseCoord f.chart
  let e:=fun b (z : V)=>ψ z b
  have reg (z) (hz : z∈P) : ContDiffAt ℝ ∞ ψ z:=f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (sub hz))
  let basis:=of_development h.op E (measured E d) e (fun _=>1) (fun _=>one_ne_zero) h.he
    (fun z hz b=>(ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt.comp z (reg z hz))
    br (fun z hz=>(gr z hz).2)
  have component (z) (hz : z∈P) (j a : Fin 3) : materialColumns f z j a=velocity E e j a z :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp ((reg z hz).differentiableAt (by simp)).hasFDerivAt a).fderiv.symm) _
  have smooth : DifferentiableAt ℝ (fun z=>materialColumns f z j) f.point:=by
    have two : ContDiffAt ℝ 2 ψ f.point:=(reg _ mark).of_le (by decide)
    exact ((two.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply ((h.he _ mark j).differentiableAt (by simp))
  funext a
  have proj : (fderiv ℝ (fun z=>materialColumns f z j) f.point (E i f.point)) a = fderiv ℝ (fun z=>materialColumns f z j a) f.point (E i f.point) := DFunLike.congr_fun ((hasFDerivAt_pi'.mp smooth.hasFDerivAt a).fderiv.symm) _
  rw [proj]
  have cg : (fun z=>materialColumns f z j a) =ᶠ[𝓝 f.point] velocity E e j a :=
    Filter.mem_of_superset (h.op.mem_nhds mark) fun z hz=>component z hz j a
  rw [cg.fderiv_eq]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,component _ mark] using basis.connection _ mark i j a

/-- Squared skew norm in an orthogonal ruler. The fixed stretch factors convert
the ruler to orthonormal Cartesian units before summing the nine squares. -/
def rulerSkewSquare (w : V) (b : Vec 9) (v : V) : ℝ :=
  ∑ j : Fin 3,∑ m : Fin 3,((Real.sqrt (w m)/Real.sqrt (w j))*(∑ i,v i*gamma w b i j m))^2

/-- The intrinsic nine-entry sum agrees exactly with twice the Cartesian angular
speed squared whenever the ruler carries the specified Koszul angular action. -/
theorem rulerSkewSquare_eq {k : ℝ} (g : Generator k) (w : V) (pw : ∀ i,0<w i) (b : Vec 9)
    (v : V) (A : Fin 3 → V) (gr : gram A w)
    (act : ∀ j,g.rotation (A j)=∑ i,v i • ∑ m,gamma w b i j m • A m) :
    rulerSkewSquare w b v=2*dot g.spin g.spin := by
  let U:=fun i=>(Real.sqrt (w i))⁻¹ • A i
  have sq (j) := Real.sq_sqrt (pw j).le
  have nz (j) := (Real.sqrt_pos.mpr (pw j)).ne'
  have pairing (i j) : dotProduct (A i) (A j)=if i=j then w i else 0:=gr i j
  have unit : gram U (fun _=>1):=by
    intro i j
    change dotProduct ((Real.sqrt (w i))⁻¹ • A i) ((Real.sqrt (w j))⁻¹ • A j)=_
    rw [smul_dotProduct,dotProduct_smul,pairing]
    by_cases h : i=j
    · subst j; simp only [if_pos rfl,smul_eq_mul];field_simp [nz]
    · simp [h]
  have entry (j m : Fin 3) : dotProduct (crossProduct g.spin (U j)) (U m)=
      (Real.sqrt (w m)/Real.sqrt (w j))*(∑ i,v i*gamma w b i j m) := by
    rw [←g.rotation_eq_cross]
    change dotProduct (g.rotation ((Real.sqrt (w j))⁻¹ • A j)) ((Real.sqrt (w m))⁻¹ • A m)=_
    rw [map_smul,act,smul_dotProduct,dotProduct_smul]
    have ip (i) : dotProduct (∑ l,gamma w b i j l • A l) (A m)=gamma w b i j m*w m:=by
      simpa [dotProduct,Finset.sum_apply] using dot_combination gr (gamma w b i j) m
    have sumdot (X : Fin 3 → V) (y : V) : dotProduct (∑ i,X i) y=∑ i,dotProduct (X i) y:=by simp only [Fin.sum_univ_three,add_dotProduct]
    rw [sumdot]
    simp only [smul_dotProduct,smul_eq_mul,ip,←mul_assoc,←Finset.sum_mul]
    field_simp [nz] <;> ring_nf <;> rw [sq m] <;> ring
  have h:=spin_norm_in_ruler U unit g.spin
  simp only [entry] at h
  change rulerSkewSquare w b v/2=dot g.spin g.spin at h
  linarith

/-- The two squared Cartesian Hilbert–Schmidt readings are explicit fixed-spectrum
expressions in the measured state, signed velocity components and common rate. -/
theorem physical_alignment_hs_squares {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (Y D : Generator k) (v : V)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (vel : Y.field f.chart.base.coords=∑ i,v i • materialColumns f f.point i) :
    similarityHS Y^2=3*k^2+rulerSkewSquare (fun _=>1) (brackets f.state) v ∧
    similarityHS D^2=3*k^2+rulerSkewSquare d (brackets f.state) v := by
  let E:=eigenFrame d f.axes
  let A:=materialColumns f f.point
  let S:=KillingData.generator (0,Y.field f.chart.base.coords)
  let T:=KillingData.generator (0,D.field f.point)
  have pair:=paired_mark_columns f 1 S T v
    (by simpa [S,T,KillingData.generator_field,KillingData.field] using law.self_of_nhds)
    (by simpa [S,KillingData.generator_field,KillingData.field,columns_at_mark] using vel)
  have image : D.field f.point=∑ i,v i • E i f.point:=by
    simpa [T,E,KillingData.generator_field,KillingData.field,radiusRulers,chartReading] using pair
  have rates:=physical_similarity_director_rates f Y D pos inj law
  have cols:=physical_dual_koszul f pos inj
  have cur (j) : D.rotation (E j f.point)=∑ i,v i • ∑ m,gamma d (brackets f.state) i j m • E m f.point := by
    rw [←(rates j).1,image,map_sum];apply Finset.sum_congr rfl;intro i _;rw [map_smul];exact congrArg (v i • ·) (cols i j).1
  have mat (j) : Y.rotation (A j)=∑ i,v i • ∑ m,gamma (fun _=>1) (brackets f.state) i j m • A m := by
    rw [←(rates j).2,image,map_sum];apply Finset.sum_congr rfl;intro i _;rw [map_smul];exact congrArg (v i • ·) (cols i j).2
  have gs:=(radius_ruler_mark f zero_lt_one pos inj).2.1
  have ga:=gs.2.2.1
  rw [columns_at_mark] at ga
  have ge : gram (fun i=>E i f.point) d:=by simpa [E,radiusRulers,chartReading] using gs.2.1
  exact ⟨by rw [similarityHS_sq,rulerSkewSquare_eq Y _ (by simp) _ _ A ga mat],
         by rw [similarityHS_sq,rulerSkewSquare_eq D _ pos _ _ _ ge cur]⟩

end
end Ericksen.Plane.Dilation
