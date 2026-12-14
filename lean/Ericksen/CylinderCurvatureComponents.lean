import Ericksen.ScrewCurvatureVariation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- First Cartesian strain jet with given radial and axial columns and the angular rotation of the value. -/
def cylinderFirstColumns (X R Z : Mat) : StrainOne := (X,![R,turningEntry X,Z])

/-- The independent entries of a symmetric variation with constant trace and axial normal entry. -/
def shearVariationMatrix (f s r t : ℝ) : Mat := !![-f,s,r;s,f,t;r,t,0]

/-- The second Cartesian word follows by applying the radial, rotating angular, or axial derivative to the first columns. -/
def cylinderSecondEntry (U R Z : StrainOne) (i j k l : Fin 3) : ℝ :=
  (![R.2 j k l-U.2 j k l,slotSign j*U.2 (rotatedIndex j) k l+
    (slotSign k*U.2 j (rotatedIndex k) l+slotSign l*U.2 j k (rotatedIndex l)),Z.2 j k l] : V) i

/-- Combine the four ordered second derivatives with the differential of the two Christoffel pairings. -/
def cylinderCurvatureComponent (J U R Z : StrainOne) (V : Mat) (i j a b : Fin 3) :=
  let w := cylinderSecondEntry U R Z
  2*(Matrix.det (n:=Fin 3) J.1)*(w j b i a+w i a j b-w j a i b-w i b j a)-
    (curvaturePairRate J U V i b j a-curvaturePairRate J U V i a j b)

/-- At a stationary pure mark the polarized curvature component vanishes in the three physical first-column jets measured on u, Au and Bu. -/
theorem cylinder_curvature_components_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let X := fun (w : idealTangent (screwLocus d G H k l) o)=>matrixVariation (screwTensorReading d G 1) o w.val
    let j := fun w=>cylinderFirstColumns (X w) (X (A w)) (X (B w))
    ∃ V : Mat,∀ i k a b,cylinderCurvatureComponent (cylinderFirstColumns (cylindricalMatrix d G v) 0 0)
        (j u) (j (A u)) (j (B u)) V i k a b=0 := by
  intro o A B X j
  let T := idealTangent (screwLocus d G H k l) o
  let W := fun (w : T)=>screwWordVariation d G o w.val
  let J := screwCartesianJet d G 1
  let p := (J o).1.1
  let q := fun (w : T)=>(fderiv ℝ J o w.val).1.1
  let C := cylindricalMatrix d G v
  have member : o∈screwLocus d G H k l := by change pureCoreInclusion v∈_;rw [pure_core_inclusion_apply];exact pure_state_in_screw_locus mem
  have val (w : T) (i k : Fin 3) : W w [] i k=X w i k := by unfold W screwWordVariation;rw [screw_empty_word_tensor];rfl
  have r (w : T) (q : List (Fin 3)) (i k : Fin 3) : W w (0::q) i k=W (A w) q i k-(q.length:ℝ)*W w q i k := tangent_screw_word_meridian pos inj w 0 rf q i k
  have z (w : T) (q : List (Fin 3)) (i k : Fin 3) : W w (2::q) i k=W (B w) q i k := by
    have eq := tangent_screw_word_meridian pos inj w 1 zf q i k;change _=_-(0:ℝ)*_ at eq;simpa only [zero_mul,sub_zero] using eq
  have ang (w : T) (q : List (Fin 3)) (i k : Fin 3) : W w (1::q) i k=turnWord q i k (W w) := stationary_screw_angular_variation pos inj mem zf w q i k
  have first (w : T) (n i k : Fin 3) : W w [n] i k=(j w).2 n i k := by
    fin_cases n
    · change W w (0::[]) i k=_; rw [r];simp [val,j,cylinderFirstColumns]
    · change W w (1::[]) i k=_;rw [ang];fin_cases i <;> fin_cases k <;> simp [turnWord,slotSign,rotatedIndex,val,j,cylinderFirstColumns,turningEntry]
    · change W w (2::[]) i k=_;rw [z,val];rfl
  have second (n m i k : Fin 3) : W u [n,m] i k=cylinderSecondEntry (j u) (j (A u)) (j (B u)) n m i k := by
    fin_cases n
    · change W u (0::[m]) i k=_;rw [r];simp [first,cylinderSecondEntry]
    · change W u (1::[m]) i k=_;rw [ang];simp [turnWord,first,cylinderSecondEntry]
    · change W u (2::[m]) i k=_;rw [z,first];rfl
  have cv : p.1=C := by
    ext i k;have e := screw_jet_word d G none none none i k o
    change p.1 i k=screwWord d G [] i k o at e
    rw [e,screw_empty_word_tensor];exact congrArg (fun M : Mat=>M i k) (pure_screw_tensor d G v)
  have pv : p=cylinderFirstColumns C 0 0 := by
    refine Prod.ext cv ?_;funext n i k
    have e := screw_jet_word d G none none (some n) i k o
    change p.2 n i k=screwWord d G [n] i k o at e
    rw [e]
    have t (i k : Fin 3) : screwWord d G [] i k o=C i k := by rw [screw_empty_word_tensor];exact congrArg (fun M : Mat=>M i k) (pure_screw_tensor d G v)
    have mer (n : Fin 2) (fix : screwStateField d G n o=0) := actual_screw_word_meridian pos inj member [] i k n
    fin_cases n
    · simpa [meridianAxis,lieReading,rf,show screwStateField d G 0 o=0 from rf,cylinderFirstColumns] using (mer 0 rf).symm
    · have rot := actual_screw_word_angular pos inj member [] i k
      rw [show o (.inr 0)=0 from rfl,zero_div,zero_mul,add_zero] at rot
      change screwWord d G [1] i k o=_;rw [rot]
      fin_cases i <;> fin_cases k <;> simp [t,cylinderFirstColumns,rotatedIndex,slotSign,turnWord,turningEntry]
    · simpa [meridianAxis,lieReading,show screwStateField d G 1 o=0 from zf,cylinderFirstColumns] using (mer 1 zf).symm
  have qv (w : T) : q w=j w := by
    refine Prod.ext ?_ ?_
    · funext i k
      exact (screw_probe_variation d G o w.val none none none i k).trans (val w i k)
    · funext n i k
      exact (screw_probe_variation d G o w.val none none (some n) i k).trans (first w n i k)
  let V := fun k l=>fderiv ℝ (fun z : StrainOne=>(Matrix.adjugate (n:=Fin 3) z.1) k l) p (q u)
  refine ⟨V,fun i k a b=>?_⟩
  have law := screw_curvature_word_rate pos inj u i k a b
  change 2*(∏ i,d i)*(W u [k,b] i a+W u [i,a] k b-W u [k,a] i b-W u [i,b] k a)=curvaturePairRate p (q u) V i b k a-curvaturePairRate p (q u) V i a k b at law
  have det : C.det=∏ i,d i := by
    change (cylindricalMatrix d G v).det=_
    exact actual_strain_determinant pos inj mem
  rw [pv,qv,←det] at law
  simp only [second] at law
  exact sub_eq_zero.mpr law

end
end Ericksen.Plane.CylinderModes
