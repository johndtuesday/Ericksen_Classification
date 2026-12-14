import Ericksen.ProperRulerBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The signed principal coefficient of the longitudinal divergence row in
the ordered pair of rulers, evaluated with the original proper velocities. -/
def properRowSymbol (s t : OrbitSection) (Y D : Generator 1) (x : P) : Sym :=
  let S:=properOrbitReading Y s x;let T:=properOrbitReading D t x
  fluxSymbol (S.density x) (T.speed x) (S.metric x)

/-- Right hand side after removing the explicit zoom factor. The second
term is the signed connection drift in the ordering of the sections. -/
def properRowSource (s t : OrbitSection) (Y D : Generator 1) (k L : ℝ) (x : P) : ℝ :=
  let S:=properOrbitReading Y s;let T:=properOrbitReading D t
  let b:=fun z=>(T z).connection z-(S z).connection z
  let A:=properRowSymbol s t Y D
  (S x).density x*(k+L-3*((T x).speed x/(S x).speed x))+
    3*((S x).connection x 0*fluxComponent A b 0 x+(S x).connection x 1*fluxComponent A b 1 x)

/-- Every fixed spatial derivative of the signed principal coefficient is
uniformly bounded on any pair of rulers satisfying the derived bounds. -/
theorem proper_symbol_jets {U : Set P} (op : IsOpen U) {s t : ℕ → OrbitSection} {Y D : Generator 1}
    (a : ProperRulerBounds U s Y) (b : ProperRulerBounds U t D) (k : ℕ) :
    UniformJets k U (fun n=>properRowSymbol (s n) (t n) Y D) := by
  have inv:= (discr_jets op (a.metric k)).inv op a.metric_floor
  have factor:=(a.density k).mul op (b.speed k)
  apply UniformJets.pi op;intro j;fin_cases j
  · simpa only [properRowSymbol,fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_zero,div_eq_mul_inv] using factor.mul op ((a.metric k 2).mul op inv)
  · simpa only [properRowSymbol,fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_one,head_cons,div_eq_mul_inv] using factor.mul op (((a.metric k 1).neg op).mul op inv)
  · simpa only [properRowSymbol,fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_two,head_cons,tail_cons,div_eq_mul_inv] using factor.mul op ((a.metric k 0).mul op inv)

/-- In either orientation the coefficient of ε on the right hand side of
the physical pressure equation has uniform jets of every fixed order. -/
theorem proper_source_jets {U : Set P} (op : IsOpen U) {s t : ℕ → OrbitSection} {Y D : Generator 1}
    (a : ProperRulerBounds U s Y) (b : ProperRulerBounds U t D) (k L : ℝ) (j : ℕ) :
    UniformJets j U (fun n=>properRowSource (s n) (t n) Y D k L) := by
  let A:=fun n=>properRowSymbol (s n) (t n) Y D
  let B:=fun n z=>(properOrbitReading D (t n) z).connection z-(properOrbitReading Y (s n) z).connection z
  have sym:=proper_symbol_jets op a b j
  have phase : UniformJets j U B:=(b.connection j).sub op (a.connection j)
  have rows (i l : Fin 2) : UniformJets j U (fun n x=>symRows (A n x) i l):=by
    fin_cases i <;> fin_cases l <;> exact sym.map op (ContinuousLinearMap.proj _)
  have J (i : Fin 2) : UniformJets j U (fun n=>fluxComponent (A n) (B n) i):=
    ((rows i 0).mul op (phase.map op (ContinuousLinearMap.proj 0))).add op
      ((rows i 1).mul op (phase.map op (ContinuousLinearMap.proj 1)))
  have rat:=(b.speed j).mul op ((a.speed j).inv op a.speed_floor)
  have cart:=(a.density j).mul op ((UniformJets.const (k+L)).sub op ((UniformJets.const 3).mul op rat))
  let conn:=a.connection j
  have drift:=((conn.map op (ContinuousLinearMap.proj 0)).mul op (J 0)).add op
    ((conn.map op (ContinuousLinearMap.proj 1)).mul op (J 1))
  simpa only [properRowSource,div_eq_mul_inv] using cart.add op ((UniformJets.const 3).mul op drift)

/-- Reversing the relative one-form reverses the divergence of its flux. -/
theorem neg_flux_div (A : P → Sym) (b : P → P) (x : P) :
    fluxDiv A (fun z=> -b z) x= -fluxDiv A b x := by
  have eq (i) : fluxComponent A (fun z=> -b z) i=fun z=> -fluxComponent A b i z:=by
    funext z;simp [fluxComponent,neg_add_rev,add_comm]
  simp only [fluxDiv,eq,partial₂,fderiv_neg,ContinuousLinearMap.neg_apply];ring

end
end Ericksen.Plane.Dilation
