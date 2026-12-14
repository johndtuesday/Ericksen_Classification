import Ericksen.SingularRulerIntegration

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Matrix Compatibility CylinderModes

/-- The inverse-weighted Gram matrix in fixed Cartesian coordinates. -/
def rulerCometric (w : V) (A : RulerColumns) (a b : Fin 3) : ℝ :=
  ∑ k,A k a*A k b/w k

private def spatialPart : RulerData →L[ℝ] RulerColumns:=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private def materialPart : RulerData →L[ℝ] RulerColumns:=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem cometric_dir (w : V) (unit : ∀ i,w i≠0) (A : RulerColumns) (s : Vec 9) (i a b : Fin 3) :
    (∑ k,(frameRate w s A i k a*A k b+A k a*frameRate w s A i k b)/w k)=0 := by
  have pair (j k : Fin 3) : gamma w s i k j/w k= -(gamma w s i j k/w j):=by
    have eq:=(reading_koszul_identities w unit s i k j).2
    field_simp [unit];linarith only [eq]
  let f:=fun k j=>gamma w s i k j*A j a*A k b/w k
  have flip (k j : Fin 3) : A k a*(gamma w s i k j*A j b)/w k= -f j k := by
    dsimp [f];linear_combination A k a*A j b*pair j k
  simp only [frameRate,add_div,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,Finset.sum_div,flip,Finset.sum_neg_distrib]
  change (∑ k,∑ j,f k j)+ -(∑ k,∑ j,f j k)=0
  rw [Finset.sum_comm];abel

private theorem cometric_diff (w : V) (P : RulerData →L[ℝ] RulerColumns) (X : RulerData) (a b : Fin 3) :
    DifferentiableAt ℝ (fun z=>rulerCometric w (P z) a b) X := by
  unfold rulerCometric
  apply DifferentiableAt.sum (u:=Finset.univ);intro k _
  have reg:=differentiableAt_pi.mp (P.differentiableAt (x:=X)) k
  have coord (j : Fin 3) : DifferentiableAt ℝ (fun z=>P z k j) X:=differentiableAt_pi.mp reg j
  simp only [div_eq_mul_inv]
  exact ((coord a).mul (coord b)).mul_const (w k)⁻¹

private theorem cometric_conserved (d w : V) (unit : ∀ i,w i≠0) (P : RulerData →L[ℝ] RulerColumns)
    (rate : ∀ i X,P (directorRate d i X)=frameRate w (brackets X.1) (P X) i)
    {T : V → RulerData} {r : ℝ} (pr : 0<r) (law : ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x)
    (x : V) (hx : x∈ball 0 r) (a b : Fin 3) : rulerCometric w (P (T x)) a b=rulerCometric w (P (T 0)) a b := by
  let Q:=fun X : RulerData=>rulerCometric w (P X) a b
  have zero (X : RulerData) (i : Fin 3) : fderiv ℝ Q X (directorRate d i X)=0:=by
    let W:=directorRate d i X
    let path:=fun t : ℝ=>X+t • W
    have dd : HasDerivAt path W 0:=by simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add X
    have pd:=P.hasFDerivAt.comp_hasDerivAt 0 dd
    have h (k a):=hasDerivAt_pi.mp (hasDerivAt_pi.mp pd k) a
    have vari:=HasDerivAt.sum (u:=Finset.univ) (fun k _=>((h k a).mul (h k b)).div_const (w k))
    have hq:=(show DifferentiableAt ℝ Q (path 0) from cometric_diff ..).hasFDerivAt.comp_hasDerivAt 0 dd
    have eq:=hq.unique vari
    simp only [path,zero_smul,add_zero,Function.comp_apply,W,rate] at eq
    exact eq.trans (by simpa only [mul_comm,add_comm] using cometric_dir w unit (P X) (brackets X.1) i a b)
  have diff (z : V) (hz : z∈ball 0 r) : DifferentiableAt ℝ (Q ∘ T) z:=(cometric_diff ..).comp z (law z hz).1
  apply isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (f:=Q ∘ T) (convex_ball _ _).isPreconnected
    (fun y hy=>(diff y hy).differentiableWithinAt) _ hx (mem_ball_self pr)
  intro y hy
  rw [fderiv_comp y (cometric_diff ..) (law y hy).1]
  ext v
  change fderiv ℝ Q (T y) (fderiv ℝ T y v)=0
  rw [←basis_sum v,map_sum]
  simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,(law y hy).2,cartesianRate,map_sum,zero,map_smul,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]

/-- Both inverse-weighted Cartesian Gram matrices are constant on the whole ball
of a reconstructed solution. This follows directly from the two Koszul equations. -/
theorem ruler_metrics_constant (d : V) (unit : ∀ i,d i≠0) {T : V → RulerData} {r : ℝ}
    (pr : 0<r) (law : ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x) (x : V) (hx : x∈ball 0 r) :
    rulerCometric d (T x).2.1=rulerCometric d (T 0).2.1 ∧
    rulerCometric (fun _=>1) (T x).2.2.1=rulerCometric (fun _=>1) (T 0).2.2.1 := by
  exact ⟨funext fun a=>funext fun b=>cometric_conserved d d unit spatialPart (fun _ _=>rfl) pr law x hx a b,
    funext fun a=>funext fun b=>cometric_conserved d _ (fun _=>one_ne_zero) materialPart (fun _ _=>rfl) pr law x hx a b⟩

/-- Canonical orientation-preserving rulers for reconstructing a given formal
state. Spatial rows have lengths equal to the positive square roots of the spectrum. -/
def initialRealRulers (d : V) (s : Vec 17) : RulerData :=
  (s,(diagonal fun i=>Real.sqrt (d i) : Mat),(1 : Mat),0)

/-- The initially normalized Cartesian Gram matrices stay equal to the identity. -/
theorem canonical_ruler_cometrics (d : V) (pos : ∀ i,0<d i) (s : Vec 17) {T : V → RulerData} {r : ℝ}
    (pr : 0<r) (init : T 0=initialRealRulers d s) (law : ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x)
    (x : V) (hx : x∈ball 0 r) : rulerCometric d (T x).2.1=(1:Mat) ∧ rulerCometric (fun _=>1) (T x).2.2.1=(1:Mat) := by
  rw [(ruler_metrics_constant d (fun i=>(pos i).ne') pr law x hx).1,
    (ruler_metrics_constant d (fun i=>(pos i).ne') pr law x hx).2,init]
  constructor <;> ext a b
  · change (∑ k,diagonal (fun i=>Real.sqrt (d i)) k a*diagonal (fun i=>Real.sqrt (d i)) k b/d k)=(1:Mat) a b
    by_cases h : a=b
    · subst b
      simp [diagonal_apply,ite_mul,ite_div,←sq,Real.sq_sqrt (pos _).le,div_self (pos _).ne']
    · simp [diagonal_apply,one_apply,ite_mul,ite_div,h,Ne.symm h]
  · change (∑ k,(1:Mat) k a*(1:Mat) k b/1)=(1:Mat) a b
    simp [one_apply,ite_mul,eq_comm]

end
end Ericksen.Plane.Dilation
