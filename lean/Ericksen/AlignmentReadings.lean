import Ericksen.PhysicalPairedPoleAlternative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Euclidean length of a Cartesian reading, in any finite number of slots. -/
def readingLength {n : ℕ} (v : Vec n) : ℝ := Real.sqrt (dotProduct v v)

/-- The Hilbert–Schmidt length of the full Cartesian derivative of a similarity. -/
def similarityHS {k : ℝ} (g : Generator k) : ℝ :=
  Real.sqrt (∑ i : Fin 3, let c:=k • basisVector i+g.rotation (basisVector i); dot c c)

/-- The physical line-angle sine at a marked material director. -/
def directorSine {d : V} (f : BasedFrame d) (v : V) (i : Fin 3) : ℝ :=
  readingLength (crossProduct ((readingLength v)⁻¹ • v) (materialColumns f f.point i))

/-- Squaring Euclidean length recovers the sum of squares, even at zero. -/
theorem readingLength_sq {n : ℕ} (v : Vec n) : readingLength v ^ 2 = dotProduct v v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i))

/-- Positive changes of units multiply Euclidean length by that same factor. -/
theorem readingLength_smul {n : ℕ} {t : ℝ} (pt : 0≤t) (v : Vec n) :
    readingLength (t • v)=t*readingLength v := by
  simp only [readingLength,smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_assoc,←pow_two]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pt]

/-- The Hilbert–Schmidt square separates the dilation rate and angular velocity. -/
theorem similarityHS_sq {k : ℝ} (g : Generator k) :
    similarityHS g ^ 2=3*k^2+2*dot g.spin g.spin := by
  unfold similarityHS
  rw [Real.sq_sqrt (by dsimp [dot]; exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>mul_self_nonneg _)]
  simp [Generator.rotation_eq_cross,Fin.sum_univ_three,basisVector,crossProduct,dot]
  ring

/-- The material derivative norm alone controls the absolute dilation rate. -/
theorem similarityHS_ge_rate {k : ℝ} (g : Generator k) : |k|≤similarityHS g := by
  have h:=similarityHS_sq g
  have nn : 0≤dot g.spin g.spin:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
  have hn : 0≤similarityHS g:=Real.sqrt_nonneg _
  nlinarith [sq_abs k,sq_nonneg k]

/-- For a fixed positive simple spectrum each measured line sine belongs to the unit interval. -/
theorem directorSine_bounds {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {v : V} (pv : 0<readingLength v) (i : Fin 3) :
    0≤directorSine f v i ∧ directorSine f v i≤1 := by
  let a:=materialColumns f f.point i
  let u:=(readingLength v)⁻¹ • v
  have gr:= (radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
  rw [columns_at_mark] at gr
  have one : dotProduct a a=1:=by simpa [a,dotProduct] using gr i i
  have uu : dotProduct u u=1:=by
    simp only [u,smul_dotProduct,dotProduct_smul,smul_eq_mul,←readingLength_sq]
    field_simp; ring
  have sq:=readingLength_sq (crossProduct u a)
  rw [cross_dot_cross,one,uu,dotProduct_comm a u] at sq
  exact ⟨Real.sqrt_nonneg _,by change readingLength (crossProduct u a)≤1; nlinarith [sq_nonneg (dotProduct u a)]⟩

end
end Ericksen.Plane.Dilation
