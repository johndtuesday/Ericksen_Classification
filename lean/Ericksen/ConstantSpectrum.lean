import Ericksen.NecessityTests
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian
open scoped ContDiff
namespace Spectrum

/-- The affine span of the two elastic tensors and a fixed stress. -/
def pencil (c : Chart) (a b : ℝ) (D : Mat) (y : V) : Mat :=
  a • spatialB c y + b • (spatialB c y).adjugate + D

private lemma transfer {T S : V → Mat} {p : V → ℝ} {o : V} (eq : S =ᶠ[𝓝 o] T)
    (b : pressureBalances T p o) : pressureBalances S p o := by
  filter_upwards [b,eventually_eventually_nhds.mpr eq] with y hp he
  refine ⟨hp.1,fun i => ?_⟩
  rw [← hp.2 i]
  apply Finset.sum_congr rfl
  intro j _
  have h := he.mono fun z hz => congrArg (fun M : Mat => M i j) hz
  exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) (Filter.EventuallyEq.fderiv_eq h)

theorem pencil_div (c : Chart) (a b : ℝ) (D : Mat) (y : V) (hy : y ∈ c.target) (i : Fin 3) :
    divergence (pencil c a b D) y i = a*divergence (spatialB c) y i +
      b*divergence (fun z => (spatialB c z).adjugate) y i := by
  simp only [divergence,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨h,k⟩ := strain_entries_smooth c y hy i j
  have eq := ((((h.differentiableAt (by simp)).hasFDerivAt.const_mul a).add
    ((k.differentiableAt (by simp)).hasFDerivAt.const_mul b)).add_const (D i j)).fderiv
  change fderiv ℝ (fun z => a*spatialB c z i j+b*(spatialB c z).adjugate i j+D i j) y _ = _
  rw [eq]
  simp

theorem pencil_pressure (c : Chart) {p q : V → ℝ} {o : V} (ho : o ∈ c.target)
    (hp : pressureBalances (spatialB c) p o)
    (hq : pressureBalances (fun z => (spatialB c z).adjugate) q o) (a b : ℝ) (D : Mat) :
    pressureBalances (pencil c a b D) (fun y => a*p y+b*q y) o := by
  filter_upwards [hp,hq,c.openTarget.mem_nhds ho] with y h k hy
  have hd := (h.1.hasFDerivAt.const_mul a).add (k.1.hasFDerivAt.const_mul b)
  refine ⟨hd.differentiableAt,fun i => ?_⟩
  rw [pencil_div _ _ _ _ _ hy,hd.fderiv,h.2,k.2]
  simp

/-- The two normalized linear energies recover separate pressures for B and adj B.
The normalization absorbs the signs and factor of two in the Cauchy stress. -/
theorem linear_pressures (c : Chart) (inc : incompressible c) :
    ∃ p q : V → ℝ, pressureBalances (spatialB c) p (c.place c.base).coords ∧
      pressureBalances (fun z => (spatialB c z).adjugate) q (c.place c.base).coords := by
  let pr := fun i : Fin 2 => (ContinuousLinearMap.proj i : Pair →L[ℝ] ℝ)
  have each (i : Fin 2) (a : ℝ) :
      ∃ p, pressureBalances (elastic c (fun u => a*u i)) p (c.place c.base).coords := by
    have smooth : ContDiff ℝ 3 (fun u : Pair => a*u i) := contDiff_const.mul (pr i).contDiff
    obtain ⟨p,N,op,hb,_,eq⟩ := inc.2 univ _ isOpen_univ (mem_univ _) smooth.contDiffOn
    exact ⟨p,Filter.mem_of_superset (op.mem_nhds hb) (fun y hy => (eq y hy).2)⟩
  obtain ⟨p,hp⟩ := each 0 (1/2)
  obtain ⟨q,hq⟩ := each 1 (-(1/2))
  have norm (i : Fin 2) (a : ℝ) (u : Pair) :
      fderiv ℝ (fun t : Pair => a*t i) u = a • pr i := ((pr i).hasFDerivAt.const_mul a).fderiv
  refine ⟨p,q,transfer (T := elastic c _) ?_ hp,transfer (T := elastic c _) ?_ hq⟩ <;>
    apply Filter.Eventually.of_forall <;> intro y <;> ext i j <;>
    simp [elastic,norm,pr,basisVector]

/-- With constant invariant values on a current neighborhood, the two linear
tests and the existing isochoric premise characterize universal equilibrium. -/
theorem constant_pair_iff (c : Chart) (v : Pair)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, tracePair (spatialB c y)=v) :
    incompressible c ↔ isochoric c ∧ ∃ p q : V → ℝ,
      pressureBalances (spatialB c) p (c.place c.base).coords ∧
      pressureBalances (fun z => (spatialB c z).adjugate) q (c.place c.base).coords := by
  constructor
  · exact fun h => ⟨h.1,linear_pressures c h⟩
  · rintro ⟨iso,p,q,hp,hq⟩
    refine ⟨iso,?_⟩
    intro Ω W _ hm _
    let a := 2*fderiv ℝ W v (basisVector 0)
    let b := -(2*fderiv ℝ W v (basisVector 1))
    have eq : elastic c W =ᶠ[𝓝 (c.place c.base).coords] pencil c a b 0 := by
      filter_upwards [fixed] with y he
      simp only [elastic,he,pencil,a,b,neg_smul,add_zero,sub_eq_add_neg]
    have bal := transfer eq (pencil_pressure c (c.mapsTo _ c.hasBase) hp hq a b 0)
    have base : tracePair (spatialB c (c.place c.base).coords)=v := Filter.EventuallyEq.eq_of_nhds fixed
    refine ⟨fun z => a*p z+b*q z,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
    filter_upwards [fixed,bal] with y he h
    exact ⟨by rwa [he,← base],h⟩

def nextIndex : Fin 3 → Fin 3 := ![1,2,0]
def lastIndex : Fin 3 → Fin 3 := ![2,0,1]

/-- The current principal projector from its two constant interpolation weights. -/
def projector (c : Chart) (d : V) (i : Fin 3) : V → Mat :=
  let L := (d i-d (nextIndex i))*(d i-d (lastIndex i))
  pencil c (d i/L) (1/L) ((-(d i*(d (nextIndex i)+d (lastIndex i)))/L) • (1:Mat))

private lemma adj_diag (d : V) : (diagonal d).adjugate =
    diagonal (fun i : Fin 3 => d (nextIndex i)*d (lastIndex i)) := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [diagonal_apply,nextIndex,lastIndex]
  ring

/-- On any orthogonal eigenframe, the interpolation formula equals the
orthogonal projector onto the selected column. No frame derivatives are assumed. -/
theorem projector_eq (c : Chart) (d : V) (distinct : Function.Injective d) (i : Fin 3) (y : V)
    (U : Mat) (orth : U.transpose*U=1) (spec : spatialB c y = BlockStress.conjugate U (diagonal d)) :
    projector c d i y = BlockStress.conjugate U (diagonal (basisVector i)) := by
  let j := nextIndex i
  let k := lastIndex i
  let L := (d i-d j)*(d i-d k)
  have dij : d i ≠ d j := distinct.ne (by fin_cases i <;> decide)
  have dik : d i ≠ d k := distinct.ne (by fin_cases i <;> decide)
  have den : L ≠ 0 := mul_ne_zero (sub_ne_zero.mpr dij) (sub_ne_zero.mpr dik)
  have row : (d i/L) • diagonal d + (1/L) • diagonal (fun l : Fin 3 => d (nextIndex l)*d (lastIndex l)) +
      (-(d i*(d j+d k))/L) • (1:Mat) = diagonal (basisVector i) := by
    ext m n
    by_cases eq : m=n
    · subst n
      simp only [smul_apply,add_apply,diagonal_apply_eq,one_apply_eq,smul_eq_mul,mul_one]
      field_simp [den]
      fin_cases i <;> fin_cases m <;> simp +decide [basisVector,L,j,k,nextIndex,lastIndex] <;> ring
    · simp [diagonal_apply,one_apply,eq]
  rw [← row]
  have Ieq : BlockStress.conjugate U 1=1 := by
    simp [BlockStress.conjugate,mul_eq_one_comm.mpr orth]
  unfold projector pencil
  rw [spec,BlockStress.adjugate_conj _ _ orth,adj_diag]
  change _ = BlockStress.conjugate U (_ + _ + _)
  simp only [BlockStress.conjugate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp [mul_eq_one_comm.mpr orth,L,j,k]

/-- A specified potential for each of the three current projector fields on one
neighborhood. The formula uses the same two pressure primitives for all three. -/
theorem projector_pressures (c : Chart) (inc : incompressible c) (d : V) :
    ∃ p q : V → ℝ, ∀ᶠ y in 𝓝 (c.place c.base).coords, ∀ i : Fin 3,
      let L := (d i-d (nextIndex i))*(d i-d (lastIndex i))
      let π := fun z => (d i/L)*p z+(1/L)*q z
      DifferentiableAt ℝ π y ∧ ∀ j, divergence (projector c d i) y j = fderiv ℝ π y (basisVector j) := by
  obtain ⟨p,q,hp,hq⟩ := linear_pressures c inc
  refine ⟨p,q,Filter.eventually_all.mpr (fun i => ?_)⟩
  exact pencil_pressure c (c.mapsTo _ c.hasBase) hp hq _ _ _

/-- For a fixed simple spectrum in an orthogonal eigenframe on a current germ,
the three actual column projectors have pressure primitives on one open
neighborhood. Their additive normalization is fixed by a zero sum. -/
theorem frame_pressures (c : Chart) (inc : incompressible c) (d : V) (distinct : Function.Injective d)
    (U : V → Mat) (spec : ∀ᶠ y in 𝓝 (c.place c.base).coords,
      (U y).transpose * U y = 1 ∧ spatialB c y = BlockStress.conjugate (U y) (diagonal d)) :
    ∃ π : Fin 3 → V → ℝ, (∀ z, ∑ i, π i z = 0) ∧
      near c.target (c.place c.base).coords fun y => ∀ i,
        DifferentiableAt ℝ (π i) y ∧ ∀ j,
          divergence (fun z => BlockStress.conjugate (U z) (diagonal (basisVector i))) y j =
            fderiv ℝ (π i) y (basisVector j) := by
  obtain ⟨p,q,h⟩ := projector_pressures c inc d
  let L := fun i => (d i-d (nextIndex i))*(d i-d (lastIndex i))
  let π := fun i z => d i/L i*p z+1/L i*q z
  refine ⟨π,?_,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  · intro z
    have h01 : d 0 ≠ d 1 := distinct.ne (by decide)
    have h02 : d 0 ≠ d 2 := distinct.ne (by decide)
    have h12 : d 1 ≠ d 2 := distinct.ne (by decide)
    simp [Fin.sum_univ_three,π,L,nextIndex,lastIndex]
    field_simp [sub_ne_zero.mpr h01,sub_ne_zero.mpr h02,sub_ne_zero.mpr h12,
      sub_ne_zero.mpr h01.symm,sub_ne_zero.mpr h02.symm,sub_ne_zero.mpr h12.symm]
    ring
  · apply Filter.eventually_all.mpr
    intro i
    exact transfer (spec.mono fun y hy => (projector_eq c d distinct i y (U y) hy.1 hy.2).symm)
      (h.mono fun y hy => hy i)

/-- On a fixed simple-spectrum current germ it suffices to balance two specified
principal projectors. The third pressure and its normalization follow automatically. -/
theorem two_projectors_iff (c : Chart) (d : V) (distinct : Function.Injective d) (U : V → Mat)
    (spec : ∀ᶠ y in 𝓝 (c.place c.base).coords, (U y).transpose * U y = 1 ∧
      spatialB c y = BlockStress.conjugate (U y) (diagonal d)) :
    incompressible c ↔ isochoric c ∧ ∃ p q : V → ℝ,
      pressureBalances (fun z => BlockStress.conjugate (U z) (diagonal (basisVector 0))) p
        (c.place c.base).coords ∧
      pressureBalances (fun z => BlockStress.conjugate (U z) (diagonal (basisVector 1))) q
        (c.place c.base).coords := by
  constructor
  · intro inc
    obtain ⟨π,_,N,op,hb,_,h⟩ := frame_pressures c inc d distinct U spec
    exact ⟨inc.1,π 0,π 1,Filter.mem_of_superset (op.mem_nhds hb) (fun y hy => h y hy 0),
      Filter.mem_of_superset (op.mem_nhds hb) (fun y hy => h y hy 1)⟩
  · rintro ⟨iso,p,q,hp,hq⟩
    apply (constant_pair_iff c (tracePair (diagonal d)) (spec.mono fun y hy => by
      rw [hy.2,BlockStress.pair_conj _ _ hy.1])).mpr
    let L := fun i => (d i-d (nextIndex i))*(d i-d (lastIndex i))
    let δ := d 0-d 1
    have nz (i) : L i ≠ 0 := mul_ne_zero
      (sub_ne_zero.mpr (distinct.ne (by fin_cases i <;> decide)))
      (sub_ne_zero.mpr (distinct.ne (by fin_cases i <;> decide)))
    have dn : δ ≠ 0 := sub_ne_zero.mpr (distinct.ne (by decide))
    have one (i : Fin 3) (f : V → ℝ) (bal : pressureBalances
        (fun z => BlockStress.conjugate (U z) (diagonal (basisVector i))) f (c.place c.base).coords) :
        ∀ᶠ y in 𝓝 (c.place c.base).coords, DifferentiableAt ℝ f y ∧ ∀ j,
        fderiv ℝ f y (basisVector j) = d i/L i*divergence (spatialB c) y j +
          1/L i*divergence (fun z => (spatialB c z).adjugate) y j := by
      have he := transfer (spec.mono fun y hy => projector_eq c d distinct i y _ hy.1 hy.2) bal
      filter_upwards [he,c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)] with y h hy
      exact ⟨h.1,fun j => (h.2 j).symm.trans (pencil_div _ _ _ _ _ hy _)⟩
    let a := L 0/δ
    let b := -(L 1)/δ
    refine ⟨iso,fun y => a*p y+b*q y,fun y => (-d 1*a)*p y+(-d 0*b)*q y,?_⟩
    constructor <;> filter_upwards [one 0 p hp,one 1 q hq] with y h k
    · have der := (h.1.hasFDerivAt.const_mul a).add (k.1.hasFDerivAt.const_mul b)
      refine ⟨der.differentiableAt,fun j => ?_⟩
      rw [der.fderiv]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h.2,k.2,a,b]
      field_simp [nz,dn]
      dsimp [δ]
      ring
    · have der := (h.1.hasFDerivAt.const_mul (-d 1*a)).add (k.1.hasFDerivAt.const_mul (-d 0*b))
      refine ⟨der.differentiableAt,fun j => ?_⟩
      rw [der.fderiv]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h.2,k.2,a,b]
      field_simp [nz,dn]
      dsimp [δ]
      ring

end Spectrum
end
end Ericksen.Local
