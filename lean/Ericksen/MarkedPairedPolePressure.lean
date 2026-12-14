import Ericksen.PairedPolePressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- For any choice of the aligned principal label, return of its pressure and the
partition identity force the remaining two increments to be opposite in cyclic order. -/
theorem labeled_polar_pressure_increments (P : Fin 3→V→ℝ) (sum : ∀ x,P 0 x+P 1 x+P 2 x=0)
    (i : Fin 3) (x y : V) (z : P i y=P i x) :
    ∃ c : ℝ,(P i y-P i x,P (Spectrum.nextIndex i) y-P (Spectrum.nextIndex i) x,
      P (Spectrum.lastIndex i) y-P (Spectrum.lastIndex i) x)=(0,c,-c) := by
  refine ⟨P (Spectrum.nextIndex i) y-P (Spectrum.nextIndex i) x,?_⟩
  rw [z,sub_self];congr 2
  fin_cases i <;> simp [Spectrum.nextIndex,Spectrum.lastIndex] at z ⊢ <;> linarith [sum x,sum y]

/-- From the original normalized fully twisting off-axis mark alone, develop the
reciprocal branch, select a nonremovable pole and produce all three physical pressures.
The exponent is chosen at the fixed spectrum before the mark; the signed estimate
requires no descent. Descent on a connected region meeting the stated test slab
forces the selected pressure to return there. -/
theorem marked_paired_pole_pressure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ N : ℕ,1≤N ∧ ∀ (D Y : Generator 1) (q : V),D.field q=0 → ∀ (cy : Y.field 0=0) (f : BasedFrame d),
    dot f.point f.point=1 → Y.rotation f.point≠0 →
    (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) →
    (∀ i,principalTwist f.axes i f.point≠0) → ∀ o : V,
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (h : BasedFrame (fun j=>(d j)⁻¹)) (i : Fin 3),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ h.chart=reciprocalChart f.chart ∧
      ∃ (g : DevelopedPolarFamily (fun j=>(d j)⁻¹) (poleSeedBand h Y D 0 cy) q U ω (ambientInverseStrip S)) (P : Fin 3→V→ℝ),
      (∀ j,P j o=0) ∧
      (∀ j x,HasFDerivAt (P j) ((forceForm (materialProjectorStress (fun j=>(d j)⁻¹) (placed (g.frame x).chart) j) (tubeLogPosition x)).comp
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
  by_cases vol : (∏ i,d i)=1
  · have pr (i) : 0<(d i)⁻¹:=inv_pos.mpr (pos i)
    have distinct : Function.Injective (fun j=>(d j)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
    have pv : (∏ i,(d i)⁻¹)=1:=by rw [Finset.prod_inv_distrib,vol,inv_one]
    obtain ⟨N,nN,flat⟩:=nonremovable_spectral_flatness pr distinct pv
    refine ⟨N,nN,?_⟩
    intro D Y q cq cy f unit off law twist o
    obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,blocked⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
    obtain ⟨h,ch,phys,read⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
    let c:=poleSeedBand h Y D 0 cy
    have obs : ¬polarCapExtends (fun j=>(d j)⁻¹) c U 1 e (ambientInverseStrip S):=fun cap=>
      blocked (reciprocal_chart_cap_implies_section pos inj D Y c rfl rfl rfl U ort pole S track cap)
    obtain ⟨i,K,_,η,pη,rates,_,_⟩:=flat c q U ω e (ambientInverseStrip S) _ cq ort det spin pole phys read obs
    exact ⟨U,ω,b,ort,S,e,h,i,det,pw,spin,rep,track,pole,blocked,ch,
      paired_pole_pressure pr distinct c q rfl cq U ort det ω e pw spin pole _ _ N i K η nN pη phys rates o⟩
  · refine ⟨1,le_rfl,?_⟩
    intro D Y q cq cy f
    exact (vol (based_pressure_volume f)).elim

end
end Ericksen.Plane.Dilation
