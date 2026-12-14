import Ericksen.RealStatePhysicalGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Phase Local Frame Cartesian Compatibility MvPolynomial Set Filter Topology Matrix CylinderModes

/-- On the full normalized incidence the two polynomials are actual measured
values for the specified vector, with no prior physical realization hypothesis. -/
theorem full_incidence_observables {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (prod : (∏ i,d i)=1)
    {s : Vec 17} {v : V} {k : ℝ} (inc : (s,Fin.snoc v k)∈stateKernelSet d) :
    ∃ (f : BasedFrame d) (Y D : Generator k),f.state=s ∧
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) ∧
      readingLength (brackets f.state)=1 ∧ readingLength (Y.field f.chart.base.coords)=1 ∧ |k|≤1 ∧
      eval (Sum.elim s (Fin.snoc v k)) alignmentAnglePoly=(∏ i,directorSine f (Y.field f.chart.base.coords) i^2) ∧
      eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d)=similarityHS Y^2+similarityHS D^2 := by
  obtain ⟨f,Y,D,state,_,law,vel,speed,ang⟩:=full_incidence_realization pos inj prod inc
  obtain ⟨a,e⟩:=alignment_polynomial_evaluation d s v k
  obtain ⟨py,pd⟩:=physical_alignment_hs_squares f pos inj Y D v law vel
  rw [state] at py pd
  have norm : readingLength (brackets f.state)=1:=by
    rw [state]
    have h:=inc.2.1
    have sq:=readingLength_sq (brackets s)
    change squareSum (brackets s)=1 at h
    simp only [dotProduct,←pow_two] at sq
    unfold squareSum at h
    nlinarith [show 0≤readingLength (brackets s) from Real.sqrt_nonneg _]
  refine ⟨f,Y,D,state,law,norm,speed,inc.2.2.2.1,?_,?_⟩
  · simpa only [ang] using a
  · rw [e,py,pd];ring

/-- The normalized physical power law implies the algebraic inequality on every
real incidence point. Squaring the physical estimate costs the constant 2C². -/
theorem incidence_power_of_normalized {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) {C : ℝ} {N : ℕ} (norm : normalizedPowerAtSpectrum d C N) :
    incidencePowerAtSpectrum d (2*C^2) N := by
  intro s v k inc
  obtain ⟨f,Y,D,state,law,b,unit,rate,angle,energy⟩:=full_incidence_observables pos inj prod inc
  obtain ⟨i,est⟩:=norm f k Y D law b unit rate
  let a:=directorSine f (Y.field f.chart.base.coords)
  have range (j) : 0≤a j ∧ a j≤1:=directorSine_bounds f pos inj (unit ▸ zero_lt_one) j
  have bound (j) : a j^2≤1:=pow_le_one₀ (range j).1 (range j).2
  have small : (∏ j,a j^2)≤a i^2:=by
    calc
      _ ≤ ∏ j : Fin 3, if j=i then a i^2 else 1:=by
        apply Finset.prod_le_prod (fun j _=>sq_nonneg _);intro j _
        split_ifs with h
        · rw [h]
        · exact bound j
      _=_:=by simp
  have step:=pow_le_pow_left₀ (Finset.prod_nonneg (fun j _=>sq_nonneg (a j))) small N
  have nnY : 0≤similarityHS Y:=Real.sqrt_nonneg _
  have nnD : 0≤similarityHS D:=Real.sqrt_nonneg _
  have hs := pow_le_pow_left₀ (pow_nonneg (range i).1 N) est 2
  have mix : (similarityHS Y+similarityHS D)^2 ≤ 2*(similarityHS Y^2+similarityHS D^2):=by nlinarith [sq_nonneg (similarityHS Y-similarityHS D)]
  dsimp only
  rw [angle,energy]
  calc
    _ ≤ (a i^2)^N:=step
    _ = (a i^N)^2:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (C*(similarityHS Y+similarityHS D))^2:=hs
    _ ≤ _:=by rw [mul_pow];nlinarith only [mul_le_mul_of_nonneg_left mix (sq_nonneg C)]

/-- The standard compact basic-closed real power inequality, expressed independently
of the Ericksen fields and the state space. It is the remaining analytic-algebraic
input, recorded as a proposition rather than an axiom. -/
def compactBasicClosedPower : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : Set (ι → ℝ))
    (eqs : Finset (MvPolynomial ι ℝ)) (g P Q : MvPolynomial ι ℝ),
    IsCompact K → (∀ x,x∈K ↔ (∀ p∈eqs,eval x p=0) ∧ 0≤eval x g) →
    (∀ x∈K,0≤eval x P ∧ 0≤eval x Q ∧ (eval x Q=0 → eval x P=0)) →
    ∃ C>0,∃ n : ℕ,1≤n ∧ ∀ x∈K,(eval x P)^n≤C*eval x Q

/-- Instantiating the compact real power principle suffices for the paper's two
specific polynomials. Every geometric, compactness and zero-set premise is discharged. -/
theorem incidence_power_of_basic_closed (power : compactBasicClosedPower) {d : V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (prod : (∏ i,d i)=1) :
    ∃ C>0,∃ n : ℕ,1≤n ∧ incidencePowerAtSpectrum d C n := by
  classical
  have sp : Spectrum d:=⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  let J:=fun z : Vec 17 × Vec 4=>Sum.elim z.1 z.2
  let K:=J '' stateKernelSet d
  let g : MvPolynomial (Fin 17 ⊕ Fin 4) ℝ:=1-X (.inr 3)^2
  have continuousJ : Continuous J:=continuous_pi fun i=>by
    cases i with
    | inl i=>exact (continuous_apply i).comp continuous_fst
    | inr i=>exact (continuous_apply i).comp continuous_snd
  have compact:= (compact_state_kernel d (isolated_both_rulers pos inj).1).image continuousJ
  obtain ⟨_,eqs,description⟩:=compact_polynomial_alignment_incidence d sp
  have same : scaledStates d=realStates d:=Subset.antisymm (scaledStates_subset d) (by
    intro s h
    obtain ⟨f,rfl⟩:=(real_state_iff_measured pos inj prod s).mp h
    obtain ⟨_,m,_,_,sys⟩:=f.system pos inj;exact sys.state_mem_scaled m)
  have explicit (s v) : (s,v)∈stateKernelSet d ↔ (∀ p∈eqs,eval (J (s,v)) p=0) ∧ 0≤eval (J (s,v)) g:=by
    simpa [stateKernelSet,same,g,J,sub_nonneg] using description s v
  have membership (x) : x∈K ↔ (∀ p∈eqs,eval x p=0) ∧ 0≤eval x g:=by
    constructor
    · rintro ⟨⟨s,v⟩,inc,rfl⟩;exact (explicit s v).mp inc
    · intro h
      let s:=fun i=>x (.inl i)
      let v:=fun i=>x (.inr i)
      have e : J (s,v)=x:=by funext i;cases i <;> rfl
      exact ⟨(s,v),(explicit s v).mpr (e.symm ▸ h),e⟩
  have sign (x) (hx : x∈K) : 0≤eval x alignmentAnglePoly ∧ 0≤eval x (alignmentDerivativePoly d) ∧
      (eval x (alignmentDerivativePoly d)=0 → eval x alignmentAnglePoly=0):=by
    obtain ⟨⟨s,w⟩,inc,rfl⟩:=hx
    let v:=fun i : Fin 3=>w i.castSucc
    let k:=w (Fin.last 3)
    have sn : Fin.snoc v k=w:=Fin.snoc_init_self w
    rw [←sn] at inc ⊢
    obtain ⟨f,Y,D,_,_,_,_,_,a,e⟩:=full_incidence_observables pos inj prod inc
    exact ⟨a.symm ▸ Finset.prod_nonneg (fun j _=>sq_nonneg _),e.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _),
      full_incidence_zero_inclusion pos inj prod inc⟩
  obtain ⟨C,pc,n,pn,est⟩:=power K eqs g alignmentAnglePoly (alignmentDerivativePoly d) compact membership sign
  exact ⟨C,pc,n,pn,fun s v k inc=>est (J (s,Fin.snoc v k)) ⟨_,inc,rfl⟩⟩

/-- At each admissible fixed spectrum existence of a normalized physical power
estimate is equivalent to existence of a power bound on the entire real incidence. -/
theorem normalized_power_iff_full_incidence {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) :
    (∃ C>0,∃ n : ℕ,1≤n ∧ normalizedPowerAtSpectrum d C n) ↔
    (∃ C>0,∃ n : ℕ,1≤n ∧ incidencePowerAtSpectrum d C n) := by
  constructor
  · rintro ⟨C,pc,n,pn,h⟩
    exact ⟨2*C^2,by positivity,n,pn,incidence_power_of_normalized pos inj prod h⟩
  · rintro ⟨C,pc,n,pn,h⟩
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right ..),6*n,by omega,normalized_alignment_of_polynomial pos inj pc.le h⟩

end
end Ericksen.Plane.Dilation
