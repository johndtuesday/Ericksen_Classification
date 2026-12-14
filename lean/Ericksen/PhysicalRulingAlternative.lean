import Ericksen.RulingAffineGerm
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- A unit scalar multiple of a radius vector determines its Euclidean
length, including the sign-independent normalization of the scalar. -/
theorem ruling_radial_length {v : V} {b : ℝ} (h : dot (b • v) (b • v)=1) :
    0<Real.sqrt (dot v v) ∧ |b| *Real.sqrt (dot v v)=1 := by
  change dotProduct (b • v) (b • v)=1 at h
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two] at h
  have norm:=congrArg Real.sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,Real.sqrt_one] at norm
  change |b| * Real.sqrt (dot v v)=1 at norm
  exact ⟨lt_of_le_of_ne (Real.sqrt_nonneg _) (by intro z;rw [←z,mul_zero] at norm;linarith),norm⟩

/-- The Cartesian derivative law integrates on a neighborhood of the
mark to the parallel or signed radial alternative of Lemma C.3. A zero
of the bend at the mark forces the whole local field to be parallel. -/
theorem ruling_parallel_or_radial {D : V→V} {b : V→ℝ} {x : V} (sd : ContDiffAt ℝ 2 D x) (sb : ContDiffAt ℝ 1 b x)
    (law : ∀ᶠ q in 𝓝 x,dot (D q) (D q)=1 ∧ ∀ w : V,fderiv ℝ D q w=b q • (w-dot w (D q) • D q)) :
    (b x=0 ∧ ∀ᶠ q in 𝓝 x,b q=0 ∧ D q=D x) ∨
    (b x≠0 ∧ ∃ (c : V) (ε : ℝ),(ε=1 ∨ ε= -1) ∧ ∀ᶠ q in 𝓝 x,let r:=Real.sqrt (dot (q-c) (q-c))
      0<r ∧ b q=ε/r ∧ D q=b q • (q-c)) := by
  obtain ⟨g,aff⟩:=ruling_affine_germ sd sb law
  by_cases hz : b x=0
  · left; refine ⟨hz,?_⟩
    filter_upwards [aff,law] with q h u
    have val : D q=g q • D x:=by simpa [hz] using h.2.2
    have unit:=u.1
    rw [val] at unit;change dotProduct (_ • _) (_ • _)=1 at unit
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (D x) (D x)=1 from law.self_of_nhds.1] at unit
    simp only [smul_eq_mul,mul_one] at unit
    have one : g q=1:=by nlinarith [h.1]
    exact ⟨by simpa [hz] using h.2.1,by simpa [one] using val⟩
  · right
    let c:=x-(b x)⁻¹ • D x
    let ε : ℝ:=if 0<b x then 1 else -1
    refine ⟨hz,c,ε,by dsimp [ε];split <;> simp,?_⟩
    filter_upwards [aff,law] with q h u
    have radial : D q=b q • (q-c):=by
      rw [h.2.2,h.2.1,←smul_smul];congr 1
      rw [show q-c=(b x)⁻¹ • D x+(q-x) by dsimp [c];abel,smul_add,smul_smul,mul_inv_cancel₀ hz,one_smul]
    obtain ⟨pos,len⟩:=ruling_radial_length (radial ▸ u.1)
    refine ⟨pos,(eq_div_iff pos.ne').mpr ?_,radial⟩
    by_cases s : 0<b x
    · rw [abs_of_pos (h.2.1.symm ▸ mul_pos h.1 s)] at len
      simpa [ε,s] using len
    · have neg:=mul_neg_of_pos_of_neg h.1 (lt_of_le_of_ne (le_of_not_gt s) hz)
      rw [←h.2.1] at neg;rw [abs_of_neg neg] at len
      dsimp [ε];rw [if_neg s];linarith

/-- Physical principal frame, pressure, and the based ruling dichotomy.
In the radial case the center and the sign are fixed on one neighborhood. -/
def physicalRulingAlternative (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ (D T n : V→V) (k b p : V→ℝ),ContDiffAt ℝ 2 D x ∧ ContDiffAt ℝ 2 T x ∧ ContDiffAt ℝ 2 n x ∧
    ContDiffAt ℝ 2 k x ∧ ContDiffAt ℝ 1 b x ∧ pressureBalances (Tilt.tensor n n) p x ∧
    (∀ᶠ q in 𝓝 x,gram ![D q,T q,n q] (fun _=>1) ∧ simpleLineProjector m s (A q)=vecMulVec (n q) (n q) ∧
      k q≠0 ∧ Tilt.dir D n q=0 ∧ Tilt.dir T n q=k q • T q ∧ b q=dot (Tilt.dir T D q) (T q) ∧
      ∀ w : V,fderiv ℝ D q w=b q • (w-dot w (D q) • D q)) ∧
    ((b x=0 ∧ ∀ᶠ q in 𝓝 x,b q=0 ∧ D q=D x) ∨
      (b x≠0 ∧ ∃ (c : V) (ε : ℝ),(ε=1 ∨ ε= -1) ∧ ∀ᶠ q in 𝓝 x,let r:=Real.sqrt (dot (q-c) (q-c))
        0<r ∧ b q=ε/r ∧ D q=b q • (q-c)))

/-- From the measured ruled chart, including its original projector
pressure, the based parallel-or-radial dichotomy holds in physical space. -/
theorem physical_ruling_alternative_of_chart {A : V→Mat} {m s : ℝ} {x : V}
    (chart : physicalRuledChart A m s x) : physicalRulingAlternative A m s x := by
  obtain ⟨D,b,sd,sb,⟨T,n,k,st,sn,sk,fr⟩,g⟩:=physical_bend_of_ruled_chart chart
  obtain ⟨_,p,_,_,_,_,_,_,_,_,_,_,_,_,bal,_⟩:=chart
  refine ⟨D,T,n,k,b,p,sd,st,sn,sk,sb,pressure_of_stress_germ (fr.mono fun _ h=>h.2.1.symm) bal,?_,
    ruling_parallel_or_radial sd sb (g.mono fun _ h=>⟨h.1,h.2.2⟩)⟩
  filter_upwards [fr,g] with q f h
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2,h.2.2⟩

/-- Lemma C.3 for either actual Euclidean development, under the original
incompressible predicate, positive fixed spatial double spectrum, and
the nonplanarity test in the development being considered. -/
theorem physical_paired_ruling_alternatives (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧ spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) :
    (nonplanarProjector (spatialB c) m s (placed c c.base.coords) → physicalRulingAlternative (spatialB c) m s (placed c c.base.coords)) ∧
    (nonplanarProjector (pullMetric (placed c)) m s c.base.coords → physicalRulingAlternative (pullMetric (placed c)) m s c.base.coords) := by
  obtain ⟨h,g⟩:=physical_paired_ruled_charts c inc pm ps ds spec
  exact ⟨fun z=>physical_ruling_alternative_of_chart (h z),fun z=>physical_ruling_alternative_of_chart (g z)⟩

end
end Ericksen.Repeated
