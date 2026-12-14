import Ericksen.PoleMeasuredSpectrum
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- A scalar coordinate of the developed map. -/
def poleCoordinate (K : PartialHomeomorph V V) (k : Fin 3) (y : V) := K y k

/-- The Cartesian reading of a chart column is the corresponding scalar partial. -/
theorem pole_coordinate_column {K : PartialHomeomorph V V} {y : V} (a : AnalyticAt ℝ (K : V → V) y)
    (k m : Fin 3) : fderiv ℝ (K : V → V) y (basisVector m) k=pd m (poleCoordinate K k) y :=
  (DFunLike.congr_fun ((hasFDerivAt_pi'.mp a.differentiableAt.hasFDerivAt k).fderiv) _).symm

/-- Polarizing the physical leaf length identifies the signed pairing of
any two material tangents with the Cartesian pairing of their images. -/
theorem centered_pole_pairing {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ y in 𝓝 p,∀ u v : V,u n=0 → v n=0 →
      let J:=fderiv ℝ (K : V → V) y
      poleLeafWeight L t i y*u i*v i+poleLeafWeight L t j y*u j*v j=
        e*J u 1*J v 1+f*J u 2*J v 2 := by
  filter_upwards [chart.2.2.2.2.2.2.2.2.2.2.2] with y row
  intro u v un vn J
  have hu:=(row.2.2.2.2 u un).2
  have hv:=(row.2.2.2.2 v vn).2
  have hb:=(row.2.2.2.2 (u+v) (by simp [un,vn])).2
  simp only [map_add,Pi.add_apply] at hb
  dsimp only [poleLeafWeight,J]
  linear_combination (hb-hu-hv)/2

/-- The two principal chart columns have their prescribed squared lengths,
zero mixed pairing, and nonzero spatial determinant on one physical germ. -/
theorem pole_forward_gram {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let q:=poleCoordinate K
    ∀ᶠ y in 𝓝 p,(∀ m∈[i,j],e*(pd m (q 1) y)^2+f*(pd m (q 2) y)^2=poleLeafWeight L t m y) ∧
      e*pd i (q 1) y*pd j (q 1) y+f*pd i (q 2) y*pd j (q 2) y=0 ∧ properPoleArea K i j y≠0 := by
  intro q
  filter_upwards [centered_pole_pairing chart,centered_pole_area ij ni nj chart,chart.2.2.1.eventually_analyticAt] with y pair area a
  have zi : basisVector i n=0:=by simp [basisVector,ni]
  have zj : basisVector j n=0:=by simp [basisVector,nj]
  have ii:=pair _ _ zi zi
  have jj:=pair _ _ zj zj
  have both:=pair _ _ zi zj
  simp only [pole_coordinate_column a] at ii jj both
  simp [basisVector,ij,ij.symm] at ii jj both
  have se:=chart.2.2.2.2.1
  have ne : e≠0:=by intro z;rw [z] at se;norm_num at se
  refine ⟨?_,both.symm,area.trans_ne (mul_ne_zero (div_ne_zero ne chart.2.2.2.2.2.2.1.ne')
    (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)))⟩
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · dsimp only [q];rw [ii];ring
  · dsimp only [q];rw [jj];ring

/-- The mixed coordinate second derivative is fixed by differentiating
the two signed lengths of the principal columns. -/
theorem pole_mixed_from_gram {a b c d U W s r e f : ℝ} (ne : e≠0) (nf : f≠0)
    (det : a*d-b*c≠0) (orth : e*a*c+f*b*d=0)
    (one : e*a*U+f*b*W=s*(e*a^2+f*b^2)) (two : e*c*U+f*d*W=r*(e*c^2+f*d^2)) :
    U=s*a+r*c ∧ W=s*b+r*d := by
  have x : e*a*(U-s*a-r*c)+f*b*(W-s*b-r*d)=0 := by linear_combination one-r*orth
  have y : e*c*(U-s*a-r*c)+f*d*(W-s*b-r*d)=0 := by linear_combination two-s*orth
  have z : (U-s*a-r*c)*(e*(a*d-b*c))=0 := by linear_combination d*x-b*y
  have w : (W-s*b-r*d)*(f*(a*d-b*c))=0 := by linear_combination a*y-c*x
  constructor
  · linarith [(mul_eq_zero.mp z).resolve_right (mul_ne_zero ne det)]
  · linarith [(mul_eq_zero.mp w).resolve_right (mul_ne_zero nf det)]

/-- The mixed derivative of either developing coordinate obeys the
principal connection equation, for each ordering of all three axes. -/
theorem pole_forward_mixed {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (reg : ∀ k,AnalyticAt ℝ (L k) p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ y in 𝓝 p,∀ k : Fin 2,let q:=poleCoordinate K k.succ
      pd j (pd i q) y=pd j (L i) y*pd i q y+pd i (L j) y*pd j q y := by
  let q:=poleCoordinate K
  filter_upwards [eventually_eventually_nhds.mpr (pole_forward_gram ij ni nj chart),
    chart.2.2.1.eventually_analyticAt,eventually_all.mpr fun k=>(reg k).eventually_analyticAt] with y near af reg
  have aq (k) : AnalyticAt ℝ (q k) y:=((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp af
  have sq (A : V → ℝ) (c : ℝ) (r) (a : AnalyticAt ℝ A y) :
      pd r (fun z=>c*(A z)^2) y=2*c*A y*pd r A y := by
    simp only [pow_two]
    rw [(null_partial_rules (f:=fun _=>c) (differentiableAt_const _) (a.differentiableAt.mul a.differentiableAt) r).2.2,
      (null_partial_rules a.differentiableAt a.differentiableAt r).2.2]
    simp [pd];ring
  have reading (m r) (hm : m∈[i,j]) :
      e*pd m (q 1) y*pd r (pd m (q 1)) y+f*pd m (q 2) y*pd r (pd m (q 2)) y =
      pd r (L m) y*(e*(pd m (q 1) y)^2+f*(pd m (q 2) y)^2) := by
    have eq := near.mono fun z v=>v.1 m hm
    have jet:=pd_congr eq r
    have a (k) := null_partial_analytic (aq k) m
    have sum:= (null_partial_rules (f:=fun z=>e*(pd m (q 1) z)^2) (g:=fun z=>f*(pd m (q 2) z)^2)
      (analyticAt_const.mul ((a 1).pow 2)).differentiableAt (analyticAt_const.mul ((a 2).pow 2)).differentiableAt r).1
    change pd r (fun z=>e*(pd m (q 1) z)^2+f*(pd m (q 2) z)^2) y=_ at jet
    rw [sum,sq _ _ _ (a 1),sq _ _ _ (a 2),null_weight_derivative m r (reg m),←eq.self_of_nhds] at jet
    dsimp only [q] at *;linear_combination jet/2
  have first:=reading i j (by simp)
  have second:=reading j i (by simp)
  rw [pd_commute (aq 1).contDiffAt i j,pd_commute (aq 2).contDiffAt i j] at second
  have nonzero {v : ℝ} (h : v^2=1) : v≠0 := by intro z;rw [z] at h;norm_num at h
  have det : pd i (q 1) y*pd j (q 2) y-pd i (q 2) y*pd j (q 1) y≠0 := by
    rw [mul_comm (pd i (q 2) y)];exact near.self_of_nhds.2.2
  have mix:=pole_mixed_from_gram (nonzero chart.2.2.2.2.1) (nonzero chart.2.2.2.2.2.1)
    det near.self_of_nhds.2.1 first second
  intro k
  fin_cases k
  exact mix.1
  exact mix.2
end
end Ericksen.OneTwist
