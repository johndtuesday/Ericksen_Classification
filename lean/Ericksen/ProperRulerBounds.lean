import Ericksen.ProperDiskPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- All finite derivatives of the actual section coefficients on the same
domain and sequence, and positive lower bounds for both divisors. -/
structure ProperRulerBounds (U : Set P) (s : ℕ → OrbitSection) (Y : Generator 1) : Prop where
  speed : ∀ k,UniformJets k U (fun n x=>(properOrbitReading Y (s n) x).speed x)
  density : ∀ k,UniformJets k U (fun n x=>(properOrbitReading Y (s n) x).density x)
  metric : ∀ k i,UniformJets k U (fun n x=>(properOrbitReading Y (s n) x).metric x i)
  connection : ∀ k,UniformJets k U (fun n x=>(properOrbitReading Y (s n) x).connection x)
  speed_floor : Separated U (fun n x=>(properOrbitReading Y (s n) x).speed x)
  metric_floor : Separated U (fun n x=>discr ((properOrbitReading Y (s n) x).metric x))

private theorem velocity_eq (Y : Generator 1) (s : OrbitSection) (x : P) :
    (properOrbitReading Y s x).velocity x=properSectionVelocity Y (Y.field s.origin) s.scale s.position x:=by
  simp [properOrbitReading,OrbitSection.velocity,Generator.field]

/-- Position jets, bounded marked velocities and scales, and positive
speed and signed-density margins control both the horizontal metric
and its determinant, with every fixed spatial derivative order available. -/
theorem proper_ruler_bounds (U : Set P) (op : IsOpen U) (s : ℕ → OrbitSection) (Y : Generator 1)
    (jets : ∀ k,UniformJets k U (fun n=>(s n).position))
    (bu : ∃ M : ℝ,0≤M ∧ ∀ n,‖Y.field (s n).origin‖≤M) (be : ∃ M : ℝ,0≤M ∧ ∀ n,‖(s n).scale‖≤M)
    (us : Separated U (fun n x=>(properOrbitReading Y (s n) x).speed x))
    (ds : Separated U (fun n x=>(properOrbitReading Y (s n) x).density x)) : ProperRulerBounds U s Y := by
  let S:=fun n x=>properOrbitReading Y (s n) x
  have vel (k) : UniformJets k U (fun n x=>(S n x).velocity x):=
    (proper_velocity_jets op Y _ _ _ k (jets k) bu be).congrOn op fun n x _=>(velocity_eq Y _ x).symm
  have tang (k : ℕ) (i : Fin 2) : UniformJets k U (fun n=>(s n).tangent i):=(jets (k+1)).basisPartial i
  have speed (k) : UniformJets k U (fun n x=>(S n x).speed x):=dot_family op (vel k) (vel k)
  have mixed (k i) :=dot_family op (vel k) (tang k i)
  have gram (k) (i j : Fin 2) : UniformJets k U (fun n x=>(S n x).gramEntry i j x):=by
    simpa only [OrbitSection.gramEntry,div_eq_mul_inv] using
      (dot_family op (tang k i) (tang k j)).sub op (((mixed k i).mul op (mixed k j)).mul op ((speed k).inv op us))
  refine ⟨speed,?_,?_,?_,us,?_⟩
  · intro k
    have cr : UniformJets k U (fun n x=>crossProduct ((s n).tangent 0 x) ((s n).tangent 1 x)):=by
      apply UniformJets.pi op;intro i
      have a (j) (l : Fin 3):=(tang k j).map op (ContinuousLinearMap.proj (R:=ℝ) l)
      fin_cases i <;> exact ((a 0 _).mul op (a 1 _)).sub op ((a 0 _).mul op (a 1 _))
    exact dot_family op (vel k) cr
  · intro k i;fin_cases i <;> exact gram k _ _
  · intro k;apply UniformJets.pi op;intro i
    simpa only [OrbitSection.connection,div_eq_mul_inv] using (mixed k i).mul op ((speed k).inv op us)
  · obtain ⟨a,pa,d⟩:=ds
    obtain ⟨u,pu,hu⟩:=us
    obtain ⟨B,pB,b⟩:=(speed 0).values
    refine ⟨a^2/(B+1),div_pos (pow_pos pa _) (by positivity),?_⟩
    intro n x hx
    have sp:=(hu n x hx)
    have eq:=congrArg abs (density_square (S n x) x (abs_pos.mp (pu.trans_le sp)))
    rw [abs_sq,abs_mul] at eq
    have hi : |(S n x).speed x|≤B:=b n x hx
    have lo : a≤|(S n x).density x|:=d n x hx
    apply (div_le_iff₀ (by positivity : 0<B+1)).mpr
    nlinarith [sq_le_sq₀ pa.le (abs_nonneg _) |>.mpr lo,sq_abs ((S n x).density x),
      mul_le_mul_of_nonneg_right hi (abs_nonneg (discr ((S n x).metric x))),abs_nonneg (discr ((S n x).metric x))]

/-- In an aligned spiral development a single tail provides every one of
these bounds. Any later shift of that same tail is admissible. -/
theorem proper_spiral_ruler_bounds {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0))
    (jets : ∀ k,UniformJets k c.patch (fun n=>(s n).position))
    (pv : 0<dot w.velocity w.velocity) (nm : M≠0) :
    ∃ N : ℕ,∀ j≥N,ProperRulerBounds c.patch (fun n=>s (n+j)) Y := by
  obtain ⟨d,pd,hd⟩:=proper_density_floor w Y base small pv nm
  have nn : w.velocity≠0:=fun e=>by simp [e,dot] at pv
  obtain ⟨u,pu,hu⟩:=proper_section_speed_floor Y (fun n=>Y.field (s n).origin) (fun n=>(s n).scale)
    (fun n=>(s n).position) c.base c.radius w.velocity nn base small (jets 1) (fun z hz=>⟨_,w.displacement_limit z hz⟩)
  obtain ⟨N,hn⟩:=eventually_atTop.mp (hd.and hu)
  refine ⟨N,fun j hj=>?_⟩
  apply proper_ruler_bounds _ isOpen_ball
  · exact fun k=>(jets k).reindex (fun n=>n+j)
  · obtain ⟨K,p,h⟩:=bounded_sequence base;exact ⟨K,p,fun n=>h (n+j)⟩
  · obtain ⟨K,p,h⟩:=bounded_sequence small;exact ⟨K,p,fun n=>h (n+j)⟩
  · refine ⟨u,pu,fun n x hx=>?_⟩
    simpa only [OrbitSection.speed,velocity_eq] using (hn (n+j) (hj.trans (Nat.le_add_left j n))).2 x hx
  · exact ⟨d,pd,fun n x hx=>(hn (n+j) (hj.trans (Nat.le_add_left j n))).1 x hx⟩

end
end Ericksen.Plane.Dilation
