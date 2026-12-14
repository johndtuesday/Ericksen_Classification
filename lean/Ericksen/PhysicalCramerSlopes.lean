import Ericksen.RegularRankImage

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Frame-independent scalar coordinates of a physical spherical strain. -/
def rankCoordinates (T : V → Mat) (p : V) (r : ℝ) (E : Mat) : ℝ × ℝ :=
  let G:=sphereGram T p r E
  (G 0 0,gradientSquare G)

/-- At a regular value an actual gradient-aligned frame realizes the two
rational Cramer slopes on the original ray. The sign of its actual M enters
the transverse derivative. -/
def realizesRankSlopes (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (L K S U : ℝ) : Prop :=
  let w:=rankCoordinates T p r E
  ∃ B : Mat,B.transpose*B=1 ∧ B 0=E 0 ∧ rankCoordinates T p r B=w ∧
    angularCovector (sphereGram T p r B) 0=Real.sqrt w.2 ∧ angularCovector (sphereGram T p r B) 1=0 ∧
    let M:=signedAngularShear (sphereGram T p r B)
    let k:=rankSlopes L K w.1 w.2 (S-6*w.1) (U-6/w.1)
    M≠0 ∧ gradientSpeedRate (circleGram T p r B 0)=k 0 ∧
      gradientSpeedRate (circleGram T p r B 1)=M*k 1

/-- Pointwise construction of the real aligned frame and both slope values,
from the previously derived physical system in every radial frame. -/
theorem regular_value_realizes_slopes (T : V → Mat) (p : V) (r : ℝ) (E : Mat)
    (ort : E.transpose*E=1) (L K S U : ℝ) (good : rankCoordinates T p r E∈regularRankValues L K)
    (sym : (T (p+r • E 0)).transpose=T (p+r • E 0)) (vol : (T (p+r • E 0)).det=1)
    (tr : (T (p+r • E 0)).trace=L) (inv : (T (p+r • E 0)).adjugate.trace=K)
    (all : ∀ B : Mat,B.transpose*B=1 → B 0=E 0 → regularFrameSystem T p r B L K S U) :
    realizesRankSlopes T p r E L K S U := by
  let w:=rankCoordinates T p r E
  obtain ⟨nu,ps,nh,nd⟩:=good
  obtain ⟨B,op,row,u,v,zero,s⟩:=exists_gradient_ruler T p r E ort ps
  let G:=sphereGram T p r B
  let M:=signedAngularShear G
  have same : rankCoordinates T p r B=w:=Prod.ext u s
  have g1 : G 0 0=w.1:=u
  have g2 : gradientSquare G=w.2:=s
  have dt:=orthogonal_gram_data (T:=T (p+r • E 0)) sym vol op
  have sy : G.transpose=G ∧ G.det=1:=by simpa only [G,sphereGram,row] using dt
  have trace : G.trace=L:=by simpa only [G,sphereGram,row] using (OrbitPair.trace_orthogonal B (T (p+r • E 0)) op).trans tr
  have itr : G.adjugate.trace=K:=by
    dsimp only [G,sphereGram];rw [row,BlockStress.adjugate_conj _ _ op]
    exact (OrbitPair.trace_orthogonal B _ op).trans inv
  have sq:= (regular_parallel_shape G L K sy.1 sy.2 trace itr (g1 ▸ nu) (g2 ▸ ps.ne')).1
  change M^2=shearSquare L K (G 0 0) (gradientSquare G) at sq
  rw [g1,g2] at sq
  have nm : M≠0:=by intro z;rw [z,zero_pow (by decide : 2≠0)] at sq;exact nh sq.symm
  have sys:=(all B op row) (v ▸ Real.sqrt_pos.mpr ps) zero nm
  change sphericalSystemB L K (G 0 0) (gradientSquare G) M (S-6*(G 0 0)) (U-6/(G 0 0)) _ _ at sys
  rw [g1,g2] at sys
  obtain ⟨a,b⟩:=rank_cramer_slopes _ _ _ _ _ _ _ _ _ nm sq nd sys
  exact ⟨B,op,row,same,v,zero,nm,a,((div_eq_iff nm).mp b).trans (mul_comm ..)⟩

/-- Matched pure dilations give Cramer's rational formula in an actual
material frame at every nearby regular value. The frame is constructed
from the placement and a starting radial ruler, with no prescribed alignment. -/
theorem matched_rank_cramer {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ J.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        let T:=pullMetric (placed f.chart)
        let L:=(diagonal d).trace
        let K:=(diagonal d).adjugate.trace
        rankCoordinates T p r E∈regularRankValues L K → realizesRankSlopes T p r E L K S U := by
  obtain ⟨p,q,S,U,dp,jq,_,all⟩:=matched_pure_dilation_system_B f nk D J sd sj push
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  refine ⟨p,q,S,U,dp,jq,?_⟩
  filter_upwards [all,op.mem_nhds mem,based_material_trace_pair f] with x near hx tr
  rintro r hr E ort rfl
  dsimp only
  intro good
  let z:=p+r • E 0
  have det : (chartJac (placed f.chart) z).det=1:=by
    rw [chartJac_eq (F:=placed f.chart) ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hx))).differentiableAt (by simp))]
    exact vol z hx
  exact regular_value_realizes_slopes _ _ _ _ ort _ _ _ _ good (by ext;exact pullMetric_symmetric ..)
    (by change (pullMetric (placed f.chart) z).det=1;simp [pullMetric,det_mul,det]) (congrArg (fun v : Pair=>v 0) tr) (congrArg (fun v : Pair=>v 1) tr)
    (fun B unit row=>(near r hr B unit (by rw [row])).2.2)

end
end Ericksen.Plane.Dilation
