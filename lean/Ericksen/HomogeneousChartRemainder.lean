import Ericksen.StableHomologicalPolynomial

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics Finset
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

def homogeneousValue {n : ℕ} (P : D [×n]→L[ℝ] E) (v : D) := P (fun _ => v)

theorem homogeneous_order {n : ℕ} (P : D [×n]→L[ℝ] E) : jetOrder (homogeneousValue P) n := by
  apply isBigO_iff.mpr
  exact ⟨‖P‖,Eventually.of_forall fun v => by simpa [homogeneousValue] using P.le_opNorm (fun _ => v)⟩

theorem homogeneous_analytic {n : ℕ} (P : D [×n]→L[ℝ] E) (v : D) : AnalyticAt ℝ (homogeneousValue P) v := by
  exact P.analyticAt.comp (f := fun u : D => fun _ : Fin n => u) ((ContinuousLinearMap.pi fun _ : Fin n => ContinuousLinearMap.id ℝ D).analyticAt v)

theorem homogeneous_derivative {n : ℕ} (P : D [×n]→L[ℝ] E) (v w : D) :
    fderiv ℝ (homogeneousValue P) v w=∑ i : Fin n,P (Function.update (fun _ => v) i w) := by
  have h := HasFDerivAt.multilinear_comp P fun _ : Fin n => (ContinuousLinearMap.id ℝ D).hasFDerivAt (x:=v)
  change fderiv ℝ (fun y => P (fun _ => ContinuousLinearMap.id ℝ D y)) v w=_
  rw [h.fderiv,ContinuousLinearMap.sum_apply]
  rfl

theorem homogeneous_zero_jet {n : ℕ} (deg : 2≤n) (P : D [×n]→L[ℝ] E) :
    homogeneousValue P 0=0 ∧ fderiv ℝ (homogeneousValue P) 0=0 := by
  let i : Fin n := ⟨0,by omega⟩
  constructor
  · exact P.map_coord_zero i rfl
  · ext w
    rw [homogeneous_derivative,ContinuousLinearMap.zero_apply]
    apply Finset.sum_eq_zero; intro j _
    let k : Fin n := if j=i then ⟨1,by omega⟩ else i
    have hk : k≠j := by
      dsimp [k]; split_ifs with h
      · rw [h]; intro bad; have := congrArg Fin.val bad; simp [i] at this
      · exact Ne.symm h
    exact P.map_coord_zero k (Function.update_of_ne hk _ _)

theorem homogeneous_quadratic_velocity {n : ℕ} (hn : 1≤n) (P : D [×n]→L[ℝ] E) (N : D →L[ℝ] D →L[ℝ] D) :
    jetOrder (fun v => fderiv ℝ (homogeneousValue P) v (N v v)) (n+1) := by
  apply isBigO_iff.mpr
  refine ⟨n*(‖P‖*‖N‖),Eventually.of_forall ?_⟩
  intro v
  rw [homogeneous_derivative]
  simp only [Real.norm_eq_abs,abs_pow,abs_norm]
  have term (i : Fin n) : ‖P (Function.update (fun _ => v) i (N v v))‖≤‖P‖*‖N‖*‖v‖^(n+1) := by
    have hp := P.le_opNorm (Function.update (fun _ => v) i (N v v))
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self] at hp
    have rest : (∏ j ∈ Finset.univ.erase i, ‖Function.update (fun _ => v) i (N v v) j‖)=‖v‖^(n-1) := by
      simp [Finset.prod_congr rfl (fun j (hj : j∈Finset.univ.erase i) => congrArg norm (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _))]
    rw [rest] at hp
    calc
      _ ≤ _ := hp
      _ ≤ ‖P‖*( (‖N‖*‖v‖*‖v‖)*‖v‖^(n-1)) := by gcongr; exact N.le_opNorm₂ v v
      _ = _ := by rw [show n+1=(n-1)+1+1 by omega,pow_succ,pow_succ]; ring
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖P‖*‖N‖*‖v‖^(n+1) := Finset.sum_le_sum fun i _ => term i
    _ = _ := by simp; ring

theorem truncated_diagonal (p : FormalMultilinearSeries ℝ D E) (k : ℕ) (low : ∀ j<k, ∀ v : D, p j (fun _ => v)=0) (v : D) :
    p.partialSum (k+1) v=p k (fun _ => v) := by
  simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (fun j hj => low j (Finset.mem_range.mp hj) v),zero_add]

theorem taylor_below_order {f : D → E} {n : ℕ} {p : FormalMultilinearSeries ℝ D E}
    (hp : HasFPowerSeriesAt f p 0) (ord : jetOrder f n) (k : ℕ) : k<n → ∀ v : D,p k (fun _ => v)=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have trunc := hp.isBigO_sub_partialSum_pow (k+1)
    have ex : jetOrder (fun v => f v-p k (fun _ => v)) (k+1) := by
      simpa [jetOrder,truncated_diagonal p k (fun j hj => ih j hj (lt_trans hj hk))] using trunc
    have bounded : jetOrder (fun v => p k (fun _ => v)) (k+1) :=
      ((jetOrder_weaken ord hk).sub ex).congr_left (by intro v; abel)
    exact bounded.continuousMultilinearMap_apply_eq_zero

theorem analytic_leading_homogeneous {f : D → E} {n : ℕ} (ha : AnalyticAt ℝ f 0) (ord : jetOrder f n) :
    ∃ P : D [×n]→L[ℝ] E, jetOrder (fun v => f v-homogeneousValue P v) (n+1) := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p n,?_⟩
  simpa [jetOrder,homogeneousValue,truncated_diagonal p n (fun k => taylor_below_order hp ord k)] using hp.isBigO_sub_partialSum_pow (n+1)

theorem analytic_increment_order {R : E → E} (ha : AnalyticAt ℝ R 0) {f u : D → E} {n : ℕ}
    (hf : jetOrder f 1) (hu : jetOrder u n) (hn : 1≤n)
    (cf : Tendsto f (𝓝 0) (𝓝 0)) (cu : Tendsto u (𝓝 0) (𝓝 0)) :
    jetOrder (fun v => R (f v+u v)-R (f v)-fderiv ℝ R 0 (u v)) (n+1) := by
  obtain ⟨p,hp⟩ := ha
  let g := fun v => (f v+u v,f v)
  have cg : Tendsto g (𝓝 0) (𝓝 (0,0)) := (show Tendsto (fun v => f v+u v) (𝓝 0) (𝓝 0) by simpa using cf.add cu).prodMk_nhds cf
  have one (w : E) : p 1 (fun _ => w)=fderiv ℝ R 0 w := by rw [hp.hasFDerivAt.fderiv]; rfl
  have rem := hp.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto cg
  have go : jetOrder g 1 := (hf.add (jetOrder_weaken hu hn)).prod_left hf
  have scale := go.norm_left.mul hu.norm_left
  have fin : jetOrder (fun v => ‖g v‖*‖u v‖) (n+1) := by simpa [jetOrder,pow_succ,mul_comm] using scale
  apply Asymptotics.IsBigO.trans _ fin
  simpa [Function.comp_def,g,one] using rem
end
end Ericksen.Plane.CylinderModes
