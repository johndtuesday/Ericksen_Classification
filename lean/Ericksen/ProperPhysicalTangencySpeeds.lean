import Ericksen.ProperTangentSpeeds
import Ericksen.PhysicalKillingTangency
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Every normalized bend of the actual physical net has weight one under
a common proper homothety. No sign or tangency assumption is required. -/
theorem physical_proper_bend_rates {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (A C : ℝ) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ k,along X (normalizedNetBends L A C k) y=normalizedNetBends L A C k y := by
  filter_upwards [physical_similarity_work_invariant inj net law,net.2.2.2] with y invariant data
  intro k
  have h (i j) : along X (netD L i (L j)) y=netD L i (L j) y := by simpa using (invariant i j).1
  have raw : along X (fun t=>netBends L t k) y=netBends L y k := by
    have neg (i j) : along X (fun t=> -netD L i (L j) t) y= -netD L i (L j) y := by
      simpa only [along,fderiv_neg,ContinuousLinearMap.neg_apply,neg_inj] using h i j
    fin_cases k
    exact h 2 1
    exact neg 1 2
    exact neg 2 0
    exact h 0 2
    exact h 1 0
    exact neg 0 1
  change fderiv ℝ (fun t=>netBends L t k / netBendScales A C k) y (X y)=netBends L y k/netBendScales A C k
  simp only [div_eq_mul_inv,fderiv_mul_const ((net_bends_smooth data.1 k).differentiableAt (by decide)),ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _ * along X (fun t=>netBends L t k) y=_
  rw [raw,mul_comm]

/-- At zero normal speed the affine lapse reading is the derivative of
the actual normal logarithmic length, independently of the similarity rate. -/
theorem normalized_normal_log_reading (L : Fin 3 → V → ℝ) (X : V → V) {A C : ℝ}
    (na : A≠0) (nc : C≠0) (y : V) (n : Fin 3)
    (normal : normalizedNetSpeed L X A C y n=0) :
    let B:=fun k=>normalizedNetBends L A C k y
    let c:=normalizedNetSpeed L X A C y
    tangentLogReading n B c=along X (L n) y := by
  intro B c
  have row := normalized_speed_resolution L X A C na nc y (L n)
  rw [Fin.sum_univ_three] at row
  have units (i j) : along (normalizedNetField L A C i) (L j) y =
      (netDirectionScales A C i)⁻¹ * netD L i (L j) y := by
    simp [normalizedNetField,netD,along]
  simp_rw [units] at row
  change c 0*_+c 1*_+c 2*_=along X (L n) y at row
  fin_cases n
  · change c 0=0 at normal
    rw [normal,zero_mul,zero_add] at row
    change netD L 1 (L 0) y/C*c 1-(-netD L 2 (L 0) y/1)*c 2=along X (L 0) y
    change c 1*(C⁻¹*_)+c 2*((1:ℝ)⁻¹*_)=along X (L 0) y at row
    simpa only [div_eq_mul_inv,inv_one,mul_one,one_mul,neg_mul,sub_neg_eq_add,mul_comm,mul_left_comm,mul_assoc] using row
  · change c 1=0 at normal
    rw [normal,zero_mul,add_zero] at row
    change -(-netD L 0 (L 1) y/A)*c 0+(netD L 2 (L 1) y/1)*c 2=along X (L 1) y
    change c 0*(A⁻¹*netD L 0 (L 1) y)+c 2*((1:ℝ)⁻¹*netD L 2 (L 1) y)=along X (L 1) y at row
    simp only [div_eq_mul_inv,inv_one,mul_one,one_mul] at *
    linear_combination row
  · change c 2=0 at normal
    rw [normal,zero_mul,add_zero] at row
    change netD L 0 (L 2) y/A*c 0-(-netD L 1 (L 2) y/C)*c 1=along X (L 2) y
    change c 0*(A⁻¹*netD L 0 (L 2) y)+c 1*(C⁻¹*netD L 1 (L 2) y)=along X (L 2) y at row
    simp only [div_eq_mul_inv];linear_combination row
/-- The measured velocities of a physical tangent proper homothety are
fixed rationally by the six bends for each choice of ordered principal pole.
The minor and both tangential velocities are nonzero on the same neighborhood. -/
theorem physical_proper_tangent_speeds {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (n : Fin 3) (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let A:=Real.sqrt ρ
    let C:=Real.sqrt (ρ+1)
    let B:=normalizedNetBends L A C
    let c:=normalizedNetSpeed L X A C
    ∀ᶠ y in 𝓝 F.base.coords,
      (∀ j,tangentFirst n (fun k=>B k y)*c y j=properTangentNumerator n (fun k=>B k y) j) ∧
      tangentFirst n (fun k=>B k y)≠0 ∧ ∀ j,j≠n → c y j≠0 := by
  intro ρ A C B c
  have ord : 0<ρ := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have na : A≠0 := (Real.sqrt_pos.mpr ord).ne'
  have nc : C≠0 := (Real.sqrt_pos.mpr (show 0<ρ+1 by linarith)).ne'
  let e:=normalizedNetField L A C
  let Z:=netAuxiliary e B
  filter_upwards [physical_normalized_evolution pos inj net ord,physical_proper_bend_rates A C inj net law,
    physical_leaf_tangent_transport n inj net law tangent,normalized_bends_live_near na nc net coupled,
    net.2.2.2,tangent] with y rates invs transport nz reg zero
  have hnormal : c y n=0 := by simp [c,normalizedNetSpeed,netSpeed,zero]
  have logRate : along X (L n) y= -1 := by
    have h:=transport.2.2
    unfold netLapse along at h
    rw [((reg.1 n).differentiableAt (by decide)).hasFDerivAt.exp.fderiv] at h
    change Real.exp (L n y)*along X (L n) y= -1*Real.exp (L n y) at h
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (h.trans (mul_comm _ _))
  have tb (i k) : along (e i) (B k) y=netNormalizedTable (fun k=>B k y) (Z y) k i := rates i k
  have work (k) : (∑ i,c y i*netNormalizedTable (fun j=>B j y) (Z y) k i)=B k y := by
    simp_rw [←tb]
    exact (normalized_speed_resolution L X A C na nc y (B k)).trans (invs k)
  have identity:=proper_tangent_speed_identity hnormal ((normalized_normal_log_reading L X na nc y n hnormal).trans logRate) work
  exact ⟨identity,proper_tangent_velocity_live nz identity⟩
end
end Ericksen.OneTwist
