import Ericksen.MarkedKillingClassification
import Ericksen.PhysicalEulerRank

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- The three rate-zero determining columns are injective at a fully twisting physical mark. The dimension hypothesis is the fixed-spectrum coordinate-ring bound. -/
theorem fully_twisting_killing_columns_injective {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (twist : ∀ i,principalTwist f.axes i f.point≠0) : Function.Injective (killingColumns d f.state) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨s,t,val,motion⟩ := paired_of_measured_kernel f pos inj v hv
  have z : s.spin=0 ∧ s.translation=0 := by
    by_contra! nz
    obtain ⟨i,hi⟩ := marked_euclidean_killing_exclusion f pos inj bound s t (or_iff_not_imp_left.mpr (by simpa using nz)) motion
    exact twist i hi
  have base : fderiv ℝ (placed f.chart) f.chart.base.coords (s.field f.chart.base.coords)=t.field f.point := motion.self_of_nhds
  have sv : s.field f.chart.base.coords=0 := by simp [Generator.field,s.rotation_eq_cross,z.1,z.2]
  rw [sv,map_zero,val] at base
  have fr := f.frame.self_of_nhds
  have gr := (chart_grams f.chart d pos f.axes (f.chart.mapsTo _ f.chart.hasBase) fr.2.1 fr.2.2.1).1
  funext i
  have read : dot (∑ k,v k • eigenFrame d f.axes k f.point) (eigenFrame d f.axes i f.point)=v i*d i := by
    simpa only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination gr v i
  rw [←base] at read;simp [dot] at read
  exact read.resolve_right (pos i).ne'

/-- With a fully twisting physical mark, the full four-column kernel is one line, parametrized without ambiguity by its rate. -/
theorem fully_twisting_kernel_rate_line {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃! v : V,∀ (w : V) (a : ℝ),motionColumns d f.state (Fin.snoc w a)=0 ↔ w=a • v := by
  let K := killingColumns d f.state
  let E := euler f.state
  have unique := fully_twisting_killing_columns_injective f pos inj bound twist
  have eq (w : V) (a : ℝ) : motionColumns d f.state (Fin.snoc w a)=K w+a • E := by
    funext i;change motionColumns d f.state (Fin.snoc w a) i=motionColumns d f.state (Fin.snoc w 0) i+a*euler f.state i
    simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,zero_mul,add_zero,euler,mul_assoc]
  obtain ⟨P,mark,_,_,sys⟩ := f.system pos inj
  obtain ⟨x,nx,hx⟩ := kernel_at d bound sys mark
  let w : V := fun i=>x i.castSucc
  let a := x (Fin.last 3)
  have pack : Fin.snoc w a=x := Fin.snoc_init_self x
  have z : K w+a • E=0 := (eq w a).symm.trans (pack ▸ hx)
  have na : a≠0 := by
    intro n;rw [n,zero_smul,add_zero] at z
    have zero : w=0 := unique (z.trans K.map_zero.symm)
    apply nx;rw [←pack,zero,n];funext j;refine Fin.lastCases ?_ (fun i=>?_) j
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc ..
  let v := a⁻¹ • w
  have image : K v= -E := by
    change K (a⁻¹ • w)=_;rw [map_smul,eq_neg_of_add_eq_zero_left z,smul_neg,smul_smul,inv_mul_cancel₀ na,one_smul]
  have line (b : V) (t : ℝ) : motionColumns d f.state (Fin.snoc b t)=0 ↔ b=t • v := by
    rw [eq];constructor
    · intro e; apply unique
      change K b=K (t • v);rw [map_smul,image,smul_neg];exact eq_neg_of_add_eq_zero_left e
    · rintro rfl;rw [map_smul,image,smul_neg,neg_add_cancel]
  refine ⟨v,line,fun v' h=>?_⟩
  simpa using ((h v 1).mp ((line v 1).mpr (one_smul ℝ v).symm)).symm

/-- At a fully twisting mark a common proper similarity of rate one exists on the original real neighborhood. Each prescribed rate-one kernel has unique material and spatial affine generator data there. -/
theorem fully_twisting_unique_rate_one {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ D E : Generator 1,
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x)) ∧
      ∀ P Q : Generator 1,(∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (P.field x)=Q.field (placed f.chart x)) →
        P.spin=D.spin ∧ P.translation=D.translation ∧ Q.spin=E.spin ∧ Q.translation=E.translation := by
  obtain ⟨v,line,_⟩ := fully_twisting_kernel_rate_line f pos inj bound twist
  obtain ⟨D,E,_,one⟩ := paired_similarity_of_measured_kernel f pos inj v 1 ((line v 1).mpr (one_smul ℝ v).symm)
  refine ⟨D,E,one,fun P Q two=>?_⟩
  let p := (rateCancelledKilling D P,rateCancelledKilling E Q)
  have hp : p∈matchedKillingSpace f.chart := common_rate_cancelled_killing f D E P Q one two
  have nz : p.1=0 := by
    by_contra e
    have ns : p.1.generator.spin≠0 ∨ p.1.generator.translation≠0 := by by_contra! z;exact e (Prod.ext ((killingData_spin _).symm.trans z.1) z.2)
    obtain ⟨i,hi⟩ := marked_euclidean_killing_exclusion f pos inj bound p.1.generator p.2.generator ns (by simpa only [forwardMatch,KillingData.generator_field] using hp)
    exact twist i hi
  have entire : p=0 := matched_killing_of_zero_value f pos inj hp (by change p.1.field _=0;rw [nz];simp [KillingData.field])
  have both := Prod.mk.inj (show (rateCancelledKilling D P,rateCancelledKilling E Q)=(0,0) from entire)
  have pair {D P : Generator 1} (z : rateCancelledKilling D P=0) : P.spin=D.spin ∧ P.translation=D.translation := by
    have s := congrArg Prod.fst z;have t := congrArg Prod.snd z
    simpa [rateCancelledKilling,sub_eq_zero] using And.intro s t
  exact ⟨(pair both.1).1,(pair both.1).2,pair both.2⟩
end
end Ericksen.Plane.CylinderModes
