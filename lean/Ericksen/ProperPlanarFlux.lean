import Ericksen.PhysicalProperPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Read the two section tangents together with the actual proper velocity
at the specified label. This pointwise representation reuses the existing
Gram and adjugate formulas. The frozen translation is only used for values. -/
def properOrbitReading (Y : Generator 1) (s : OrbitSection) (x : P) : OrbitSection :=
  let v:=properSectionVelocity Y (Y.field s.origin) s.scale s.position x
  ⟨⟨v,0,by intro a b;simp [dot]⟩,s.origin,s.scale,s.position⟩

/-- The velocity component of the section reading is the original field
evaluated at the restored Cartesian position. -/
theorem proper_reading_velocity (Y : Generator 1) (s : OrbitSection) (x : P) :
    (properOrbitReading Y s x).velocity x=Y.field (s.origin+s.scale • s.position x) := by
  simp [properOrbitReading,OrbitSection.velocity,Generator.field,properSectionVelocity,properIncrement,map_add,map_smul,smul_add];abel

/-- The algebraic connection of the pointwise frame is the actual proper
connection as a function of the label. -/
theorem proper_reading_connection (Y : Generator 1) (s : OrbitSection) (x : P) :
    (properOrbitReading Y s x).connection x=properConnection Y (Y.field s.origin) s.scale s.position x := by
  funext i
  simp [properOrbitReading,OrbitSection.connection,OrbitSection.mixed,OrbitSection.speed,OrbitSection.velocity,
    OrbitSection.tangent,Generator.field,properConnection]

/-- The longitudinal pressure equation on a signed section density.
The two directions use swapped readings and their own pressure slopes
and traces. The horizontal components include the density. -/
def properPlanarRow (s t : OrbitSection) (Y D : Generator 1) (ε k L : ℝ) (x : P) : Prop :=
  let S:=properOrbitReading Y s
  let T:=properOrbitReading D t
  let A:=fun z=>fluxSymbol ((S z).density z) ((T z).speed z) ((S z).metric z)
  let b:=fun z=>(T z).connection z-(S z).connection z
  fluxDiv A b x=ε*((S x).density x*(k+L-3*((T x).speed x/(S x).speed x))+
    3*((S x).connection x 0*fluxComponent A b 0 x+(S x).connection x 1*fluxComponent A b 1 x))

/-- The time component of the Piola current is fixed by the orbital row
of the Gram matrix. The two transverse components and signed density
may have either sign. -/
theorem proper_piola_time_component (s t : OrbitSection) (x : P) (v : V)
    (nz : s.speed x≠0) (test : (s.axes x).transpose.mulVec v=(t.axes x).transpose.mulVec (t.velocity x)) :
    let W:=(s.axes x).adjugate.mulVec v
    W 2=s.density x*(t.speed x/s.speed x)-(s.connection x 0*W 0+s.connection x 1*W 1) := by
  let W:=(s.axes x).adjugate.mulVec v
  have h : (orbitGram (s.metric x) (s.speed x) (s.connection x)).mulVec W=
      s.density x • (t.axes x).transpose.mulVec (t.velocity x):=by
    dsimp only [W];rw [←axes_gram s x nz,mulVec_mulVec,Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one,smul_mulVec_assoc,test,axes_det]
  have e:=congrFun h 2
  change _=s.density x*t.speed x at e
  simp [orbitGram,mulVec,dotProduct,Fin.sum_univ_three] at e
  change W 2=_
  field_simp [nz];linear_combination e

/-- A simultaneous homothety of the three chart columns and the current
multiplies the cofactor current by the cube of the scale. The rotation
has determinant one, and the based section may be singular. -/
theorem proper_cofactor_scale (Q J : Mat) (v : V) (a : ℝ) (det : Q.det=1) :
    (a • (Q*J)).adjugate.mulVec (a • Q.mulVec v)=a^3 • J.adjugate.mulVec v := by
  rw [adjugate_smul,smul_mulVec_assoc,mulVec_smul,cofactor_transport Q J v det,smul_smul]
  simp [pow_succ]

/-- Finite covariance of the chart derivative and the current in the
same rotating frame gives the required exponential time law for the
entire Piola vector, including its last component. -/
theorem proper_piola_transport (F J : V → V) (y : V) (ε : ℝ) (Q : ℝ → Mat)
    (law : ∀ᶠ t in 𝓝 (0:ℝ),let z:=y+t • basisVector 2
      (Q t).det=1 ∧ chartJac F z=Real.exp (ε*t) • (Q t*chartJac F y) ∧
        J (F z)=Real.exp (ε*t) • (Q t).mulVec (J (F y))) :
    ∀ᶠ t in 𝓝 (0:ℝ),piolaFlux F J (y+t • basisVector 2)=Real.exp (3*ε*t) • piolaFlux F J y := by
  filter_upwards [law] with t ht
  unfold piolaFlux;rw [ht.2.1,ht.2.2,proper_cofactor_scale _ _ _ _ ht.1]
  congr 1;rw [←Real.exp_nat_mul];congr 1;ring

/-- Finite homothetic transport through one time coordinate supplies the
longitudinal derivative of the cofactor current. The factor three is the
spatial dimension. The value of the transverse coordinates stays fixed. -/
theorem proper_piola_time_derivative (W : V → V) (y : V) (ε : ℝ)
    (dw : DifferentiableAt ℝ (fun z=>W z 2) y)
    (transport : ∀ᶠ t in 𝓝 (0:ℝ), W (y+t • basisVector 2) 2=Real.exp (3*ε*t)*W y 2) :
    partialD 2 (fun z=>W z 2) y=3*ε*W y 2 := by
  have path : HasDerivAt (fun t : ℝ=>y+t • basisVector 2) (basisVector 2) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVector 2 : V)).const_add y)
  have h:=dw.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)
  have k:=((Real.hasDerivAt_exp (3*ε*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (3*ε))).mul_const (W y 2)
  simpa [partialD] using h.unique (k.congr_of_eventuallyEq transport)

/-- The signed planar row follows from the actual Cartesian divergence,
the section basis and metric test, and the finite homothetic transport
law for the last Piola component. No pressure-rank division occurs. -/
theorem proper_planar_row_of_transport (s t : OrbitSection) (Y D : Generator 1) (ε k L : ℝ)
    (F J : V → V) (x : P) (dr : ContDiffAt ℝ 2 F (sliceMap x)) (dj : DifferentiableAt ℝ J (F (sliceMap x)))
    (div : vectorDiv J (F (sliceMap x))=ε*(k+L))
    (basis : ∀ᶠ z in 𝓝 x,chartJac F (sliceMap z)=(properOrbitReading Y s z).axes z)
    (metric : ∀ᶠ z in 𝓝 x,let S:=properOrbitReading Y s z;let T:=properOrbitReading D t z
      S.speed z≠0 ∧ T.speed z≠0 ∧ discr (S.metric z)≠0 ∧
        (S.axes z).transpose.mulVec (J (F (sliceMap z)))=(T.axes z).transpose.mulVec (T.velocity z))
    (transport : ∀ᶠ h in 𝓝 (0:ℝ),piolaFlux F J (sliceMap x+h • basisVector 2) 2=
      Real.exp (3*ε*h)*piolaFlux F J (sliceMap x) 2) :
    properPlanarRow s t Y D ε k L x := by
  let S:=properOrbitReading Y s;let T:=properOrbitReading D t
  let A:=fun z=>fluxSymbol ((S z).density z) ((T z).speed z) ((S z).metric z)
  let b:=fun z=>(T z).connection z-(S z).connection z
  let W:=piolaFlux F J
  have horizontal (i : Fin 2) : (fun z=>W (sliceMap z) i.castSucc)=ᶠ[𝓝 x] fluxComponent A b i:=by
    filter_upwards [basis,metric] with z bz m
    change ((chartJac F (sliceMap z)).adjugate.mulVec _) _=_
    rw [bz];exact section_horizontal_flux _ _ _ _ m.1 m.2.1 m.2.2.1 m.2.2.2 i
  have diff (i : Fin 3) : DifferentiableAt ℝ (fun z=>W z i) (sliceMap x):=by
    change DifferentiableAt ℝ (fun z=>∑ j,(chartJac F z).adjugate i j*J (F z) j) _
    exact DifferentiableAt.sum fun j _=>(cofactor_entry_diff dr i j).mul ((differentiableAt_pi.mp dj j).comp _ (dr.differentiableAt (by decide)))
  have read (i : Fin 2) : partial₂ i (fluxComponent A b i) x=partialD i.castSucc (fun z=>W z i.castSucc) (sliceMap x):=by
    have sb : sliceMap (basisVector i)=basisVector i.castSucc:=by
      funext j;fin_cases i <;> fin_cases j <;> simp [sliceMap,basisVector,Matrix.cons_val,Fin.succ]
    unfold partial₂ partialD;rw [←(horizontal i).fderiv_eq]
    change fderiv ℝ ((fun z=>W z i.castSucc) ∘ sliceMap) x _=_
    rw [fderiv_comp x (diff _) sliceMap.differentiableAt,sliceMap.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,sb]
  have time:=proper_piola_time_derivative W (sliceMap x) ε (diff 2) transport
  have h:=piola_divergence dr dj
  rw [div,basis.self_of_nhds,axes_det] at h
  have mz:=metric.self_of_nhds
  have vert:=proper_piola_time_component (S x) (T x) x _ mz.1 mz.2.2.2
  have val : W (sliceMap x)=((S x).axes x).adjugate.mulVec (J (F (sliceMap x))):=by
    change (chartJac F _).adjugate.mulVec _=_;rw [basis.self_of_nhds]
  dsimp only at vert;rw [←val] at vert
  change partial₂ 0 (fluxComponent A b 0) x+partial₂ 1 (fluxComponent A b 1) x=_
  rw [read,read,←(horizontal 0).self_of_nhds,←(horizontal 1).self_of_nhds]
  change (∑ i,partialD i (fun z=>W z i) (sliceMap x))=(S x).density x*(ε*(k+L)) at h
  rw [Fin.sum_univ_three,time,vert] at h
  simp only [show (0:Fin 2).castSucc=(0:Fin 3) from rfl,show (1:Fin 2).castSucc=(1:Fin 3) from rfl] at *
  linear_combination h

end
end Ericksen.Plane.Dilation
