import Ericksen.MatchedKillingSpace
import Ericksen.MarkedRotationFields

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- Infinitesimal Euclidean rotations intertwined by a derivative whose
three squared stretches are distinct vanish if they fix the mark. The
linear-algebra hypotheses here use only the two ordered Gram frames. -/
theorem simple_ruler_skew_intertwiner {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D : V →L[ℝ] V) (E : Fin 3 → V) (gr : gram E d)
    (units : gram (fun i => D (E i)) (fun _ => 1)) (p q : KillingData)
    (matchA : ∀ v : V,D (crossProduct p.1 v)=crossProduct q.1 (D v)) :
    p.1=0 ∧ q.1=0 := by
  let a i := rulerCoords d E (crossProduct p.1 (E i))
  have exp (i) : ∑ j,a i j • E j=crossProduct p.1 (E i) :=
    ruler_expansion d E gr (fun j => (pos j).ne') _
  have exq (i) : ∑ j,a i j • D (E j)=crossProduct q.1 (D (E i)) := by
    rw [←matchA,←exp,map_sum]; simp only [map_smul]
  have entry (F : Fin 3 → V) (w : V) (g : gram F w) (i j : Fin 3) :
      dot (∑ k,a i k • F k) (F j)=a i j*w j := by
    simpa only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination g (a i) j
  have z (i j) : a i j=0 := by
    have A := p.generator.skew (E i) (E j)
    change dot (crossProduct p.1 (E i)) (E j)+dotProduct (E i) (crossProduct p.1 (E j))=0 at A
    rw [dotProduct_comm (E i)] at A
    change dot (crossProduct p.1 (E i)) (E j)+dot (crossProduct p.1 (E j)) (E i)=0 at A
    rw [←exp,←exp,entry E d gr,entry E d gr] at A
    have B := q.generator.skew (D (E i)) (D (E j))
    change dot (crossProduct q.1 (D (E i))) (D (E j))+dotProduct (D (E i)) (crossProduct q.1 (D (E j)))=0 at B
    rw [dotProduct_comm (D (E i))] at B
    change dot (crossProduct q.1 (D (E i))) (D (E j))+dot (crossProduct q.1 (D (E j))) (D (E i))=0 at B
    rw [←exq,←exq,entry _ _ units,entry _ _ units,mul_one,mul_one] at B
    by_cases h : i=j
    · subst j; linarith
    · apply (mul_eq_zero.mp (show a i j*(d j-d i)=0 by linear_combination A-d i*B)).resolve_right
      exact sub_ne_zero.mpr (fun e => h (inj e.symm))
  have spin {F : Fin 3 → V} {w : V} (g : gram F w) (nz : ∀ i,w i≠0) (u : V)
      (ex : ∀ i,crossProduct u (F i)=0) : u=0 := by
    have all (v : V) : crossProduct u v=0 := by
      rw [←ruler_expansion w F g nz v,map_sum]; simp [ex]
    have a := congrFun (all (basisVector 0)) 1
    have b := congrFun (all (basisVector 1)) 2
    have c := congrFun (all (basisVector 2)) 0
    funext i; fin_cases i <;> simp [cross_apply,basisVector] at a b c ⊢ <;> assumption
  constructor
  · exact spin gr (fun i => (pos i).ne') _ (fun i => by rw [←exp]; simp [z])
  · exact spin units (fun _ => one_ne_zero) _ (fun i => by rw [←exq]; simp [z])

/-- A common Killing pair is determined by its material velocity at
one point of a positive simple-spectrum chart. In particular the
isotropy algebra is zero and evaluation has at most three dimensions. -/
theorem matched_killing_of_zero_value {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {p : KillingData × KillingData} (hp : p∈matchedKillingSpace f.chart)
    (zero : p.1.field f.chart.base.coords=0) : p=0 := by
  let D := fderiv ℝ (inverseCoord f.chart) f.point
  let X := radiusRulers f 1 0
  have push : ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (p.1.generator.field x)=
      p.2.generator.field (placed f.chart x) := by simpa only [KillingData.generator_field] using hp
  have rev := inverse_push_germ f.chart _ _ push
  simp only [KillingData.generator_field] at rev
  have zt : p.2.field f.point=0 := by
    have h := push.self_of_nhds
    simpa only [KillingData.generator_field,zero,map_zero] using h.symm
  have reg : ContDiffAt ℝ 2 (inverseCoord f.chart) f.point := (f.chart.smoothInverse.contDiffAt
    (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (by decide)
  have col (i) : D (X.2.1 i)=X.2.2.1 i := (radius_material_column f 1 i).symm
  have gramX := (radius_ruler_mark f zero_lt_one pos inj).2.1.2
  obtain ⟨t,s⟩ := simple_ruler_skew_intertwiner pos inj D X.2.1 gramX.1
    (by simpa only [col] using gramX.2.1) p.2 p.1
    (fun v => by simpa only [zt,map_zero,zero_add] using matched_killing_jet reg p.2 p.1 rev v)
  have clear (u : KillingData) (y : V) (h : u.1=0) (v : u.field y=0) : u=0 :=
    Prod.ext h (by simpa [KillingData.field,h] using v)
  exact Prod.ext (clear _ _ s zero) (clear _ _ t zt)

end
end Ericksen.Plane
