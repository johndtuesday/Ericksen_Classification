import Ericksen.PolarProjectorSum

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Angular translation by a fixed length on the unwrapped log-cylinder. -/
def polarAngularStep (T : ℝ) : V := ![0,T,0]

/-- On a connected open part of the log-cylinder, descent of the force under one
translation makes the corresponding pressure increment constant. -/
theorem developed_increment_constant (P : V→ℝ) (T : ℝ) (A : Set V) (op : IsOpen A) (conn : IsPreconnected A)
    (dp : Differentiable ℝ P) (desc : ∀ x∈A,fderiv ℝ P (x+polarAngularStep T)=fderiv ℝ P x) :
    ∃ c : ℝ,∀ x∈A,P (x+polarAngularStep T)-P x=c := by
  let f:=fun x=>P (x+polarAngularStep T)
  have df (x) (hx : x∈A) : HasFDerivAt f (fderiv ℝ P x) x:=by
    simpa only [f,ContinuousLinearMap.comp_id,desc x hx] using
      ((dp (x+polarAngularStep T)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (polarAngularStep T)))
  obtain ⟨v,eq⟩:=op.exists_eq_add_of_fderiv_eq conn (fun x hx=>(df x hx).differentiableAt.differentiableWithinAt)
    dp.differentiableOn (fun x hx=>(df x hx).fderiv)
  exact ⟨v,fun x hx=>by have hh : P (x+polarAngularStep T)=P x+v:=eq hx;linarith⟩

/-- A translated pressure returns on a descending connected region containing test
annuli at arbitrarily small scales (all sufficiently small scales suffice here).
The test fields read one global pressure at both endpoints of each annulus. -/
theorem tested_developed_return {l h α M : ℝ} (ord : l≤h) (pa : 0<α) (pM : 0<M) (w : PolarTubeTest l h)
    (P : V→ℝ) (k a T : ℝ) (time : 0<T) (A : Set V) (op : IsOpen A) (conn : IsPreconnected A)
    (dp : Differentiable ℝ P) (desc : ∀ x∈A,fderiv ℝ P (x+polarAngularStep T)=fderiv ℝ P x)
    (inA : ∀ᶠ b : ℝ in 𝓝[>] 0,∀ x∈Icc 1 2 ×ˢ Icc l h,polarPrismLabel b k (a,x)∈A)
    (data : ∀ᶠ b : ℝ in 𝓝[>] 0,∃ p : PolarPressurePrism l h a T b,p.pressure=P ∘ polarPrismLabel b k ∧
      ∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
        |p.angular (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.radial (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.axial (t,x)|≤M*(b*x.1)^α) :
    ∀ x∈A,P (x+polarAngularStep T)=P x := by
  obtain ⟨c,fixed⟩:=developed_increment_constant P T A op conn dp desc
  have small : c=0:=by
    apply shrinking_polar_pressure_period (a:=a) ord time pa pM w
    filter_upwards [data,inA] with b hb mem
    obtain ⟨p,ep,en⟩:=hb
    refine ⟨p,en,?_⟩
    intro x hx
    have same : polarPrismLabel b k (a,x)+polarAngularStep T=polarPrismLabel b k (a+T,x):=by
      ext j;fin_cases j <;> simp [polarPrismLabel,polarAngularStep]
    simpa only [ep,Function.comp_apply,←same] using fixed _ (mem x hx)
  exact fun x hx=>sub_eq_zero.mp ((fixed x hx).trans small)

/-- The paired-pole pressure theorem from realized, continuous shell data and the
selected spectral rates. The constructed pressures have the actual projector forces,
sum to zero, satisfy the signed bound uniformly in angular origin and length,
and have zero selected increment wherever descent and the shrinking test slab apply. -/
theorem paired_pole_pressure {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (c : MaterialCircleBand) (q : V) (sc : c.sourceCenter=0) (cd : c.spatial.field q=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω e : ℝ) (pw : 0<ω) (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V) (N : ℕ) (i : Fin 3) (K η : ℝ) (nN : 1≤N) (pη : 0<η)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (rates : polarSpectralRates d c U 1 e S G N i K η) (o : V) :
    ∃ (g : DevelopedPolarFamily d c q U ω S) (P : Fin 3→V→ℝ),
      (∀ j,P j o=0) ∧
      (∀ j x,HasFDerivAt (P j) ((forceForm (materialProjectorStress d (placed (g.frame x).chart) j) (tubeLogPosition x)).comp
        (fderiv ℝ tubeLogPosition x)) x) ∧
      (∀ x,P 0 x+P 1 x+P 2 x=0) ∧
      ∀ l h : ℝ,0<l → l≤h → ∀ w : PolarTubeTest l h,
        ∃ C>0,∃ ε>0,∀ a T : ℝ,0<T →
        (∀ b : ℝ,0<b → b<ε →
          |polarBoxIntegral l h (fun x=>polarTestWeights w x 0*(P i (polarPrismLabel b (Real.cos e) (a+T,x))-
            P i (polarPrismLabel b (Real.cos e) (a,x))))/T|≤C*((1+T⁻¹)*b^(2*(N:ℝ)⁻¹)+b^(1+(N:ℝ)⁻¹))) ∧
        ∀ A : Set V,IsOpen A → IsPreconnected A →
          (∀ x∈A,fderiv ℝ (P i) (x+polarAngularStep T)=fderiv ℝ (P i) x) →
          (∀ᶠ b : ℝ in 𝓝[>] 0,∀ x∈Icc 1 2 ×ˢ Icc l h,polarPrismLabel b (Real.cos e) (a,x)∈A) →
          ∀ x∈A,P i (x+polarAngularStep T)=P i x := by
  obtain ⟨g⟩:=developed_polar_family pos inj c q sc cd U ort det ω spin S phys
  choose P zero dp pr using fun j=>developed_pressure_prisms g j o
  refine ⟨g,P,zero,dp,developed_pressure_partition inj g o P zero dp,?_⟩
  intro l h pl ord w
  obtain ⟨M,pM,δ,pδ,stress⟩:=developed_projector_estimates pos inj c q sc cd U ort det ω e pw spin pole S G N i K η nN pη phys rates g l h pl
  have pa : 0<(N:ℝ)⁻¹:=inv_pos.mpr (by exact_mod_cast (show 0<N by omega))
  obtain ⟨C,pC,rate⟩:=signed_polar_pressure_rate ord pa pM w
  refine ⟨C,pC,δ/2,by positivity,?_⟩
  intro a T time
  have data (b : ℝ) (pb : 0<b) (thin : b<δ/2) : ∃ p : PolarPressurePrism l h a T b,p.pressure=P i ∘ polarPrismLabel b (Real.cos e) ∧
      ∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
        |p.angular (t,x)|≤M*(b*x.1)^(2*(N:ℝ)⁻¹) ∧ |p.radial (t,x)|≤M*(b*x.1)^(2*(N:ℝ)⁻¹) ∧ |p.axial (t,x)|≤M*(b*x.1)^((N:ℝ)⁻¹):=by
    have pk : Real.cos e*Real.cos e=1:=by rcases pole with rfl|rfl <;> simp
    obtain ⟨p,ep,ej,er,ez⟩:=pr i l h a T b (Real.cos e) pb pk
    refine ⟨p,ep,?_⟩
    intro t _ x hx
    rw [ej,er,ez]
    exact stress b x.1 x.2 t (mul_pos pb (lt_of_lt_of_le zero_lt_one hx.1.1))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1.2 pb.le) (by linarith)) hx.2
  constructor
  · intro b pb thin
    obtain ⟨p,ep,en⟩:=data b pb thin
    simpa only [polarPressureMean,ep,Function.comp_apply] using rate a T b p time pb en
  · intro A op conn desc mem
    apply tested_developed_return ord pa pM w (P i) (Real.cos e) a T time A op conn (fun x=>(dp i x).differentiableAt) desc mem
    have small : ∀ᶠ b : ℝ in 𝓝[>] 0,b<δ/2:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin,small] with b pb thin
    exact data b pb thin

end
end Ericksen.Plane.Dilation
