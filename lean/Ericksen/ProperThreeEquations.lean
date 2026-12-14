import Ericksen.ProperPhaseSources

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Restriction to a smaller set and discarding an initial segment preserve
any finite order of an already established family of derivative bounds. -/
theorem proper_jet_restriction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set P} (sub : T⊆S) {f : ℕ → P → E} {k N j : ℕ} (le : N≤j)
    (h : UniformJets k S (fun n=>f (n+N))) : UniformJets k T (fun n=>f (n+j)) := by
  have restrict {I : Type} {g : I → P → E} {m : ℕ} (b : spatialBounds S m g) : spatialBounds T m g:=by
    induction m generalizing I with
    | zero => obtain ⟨K,hK,hb⟩:=b;exact ⟨K,hK,fun n x hx=>hb n x (sub hx)⟩
    | succ m ih =>
      obtain ⟨⟨K,hK,hb⟩,next⟩:=b
      exact ⟨⟨K,hK,fun n x hx=>hb n x (sub hx)⟩,ih next⟩
  have shifted:=h.reindex (fun n=>n+(j-N))
  have eq (n : ℕ) : n+(j-N)+N=n+j:=by omega
  have same : UniformJets k S (fun n=>f (n+j)):=by simpa only [eq] using shifted
  exact ⟨fun n x hx=>same.regular n x (sub hx),restrict same.bounds⟩

/-- The three signed physical phase equations on a common disk and a single
sequence tail, with bounded jets for the phase, principal symbols and all
three coefficients of the inhomogeneities after removing ε. -/
def properThreeEquationControl {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c Q.u Q.v) (Y D : Generator 1) (kp km : ℝ) : Prop :=
  let S:=sourceOrbitSlice Q m.toMarkedCylinder;let T:=targetOrbitSlice Q m.toMarkedCylinder
  let b:=properDiskPhase Q m.toMarkedCylinder Y D;let A:=properDiskCurlCoeff Q m.toMarkedCylinder Y D
  let P:=fun n=>properRowSymbol (S n) (T n) Y D;let H:=fun n=>properRowSymbol (T n) (S n) D Y
  let f:=fun n=>properRowSource (S n) (T n) Y D kp (diagonal d).trace
  let h:=fun n=>properRowSource (T n) (S n) D Y km (diagonal d).adjugate.trace
  ∃ r : ℝ,0<r ∧ (∀ z∈ball m.label r,Tendsto (fun n=>b n z) atTop (𝓝 0)) ∧ ∃ N : ℕ,
    (∀ n≥N,∀ z∈ball m.label r,let ε:=(g (Q.index n)).scale
      curl (phaseJac (b n) z)=ε*A n z ∧ fluxDiv (P n) (b n) z=ε*f n z ∧ fluxDiv (H n) (b n) z= -(ε*h n z)) ∧
    ∀ k,UniformJets k (ball m.label r) (fun n=>b (n+N)) ∧ UniformJets k (ball m.label r) (fun n=>A (n+N)) ∧
      UniformJets k (ball m.label r) (fun n=>P (n+N)) ∧ UniformJets k (ball m.label r) (fun n=>H (n+N)) ∧
      UniformJets k (ball m.label r) (fun n=>f (n+N)) ∧ UniformJets k (ball m.label r) (fun n=>h (n+N))

/-- Both orders of the pressure row use one and the same relative phase:
reversing the ordering contributes exactly one minus sign. -/
theorem proper_signed_rows {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (kp km : ℝ) (n : ℕ) (z : P) :
    let S:=sourceOrbitSlice Q m n;let T:=targetOrbitSlice Q m n;let b:=properDiskPhase Q m Y D n
    properPlanarRow S T Y D S.scale kp (diagonal d).trace z →
    properPlanarRow T S D Y T.scale km (diagonal d).adjugate.trace z →
    fluxDiv (properRowSymbol S T Y D) b z=S.scale*properRowSource S T Y D kp (diagonal d).trace z ∧
    fluxDiv (properRowSymbol T S D Y) b z= -(T.scale*properRowSource T S D Y km (diagonal d).adjugate.trace z) := by
  dsimp only;let S:=sourceOrbitSlice Q m n;let T:=targetOrbitSlice Q m n
  let b:=properDiskPhase Q m Y D n
  have plus : (fun x=>(properOrbitReading D T x).connection x-(properOrbitReading Y S x).connection x)=b:=by
    funext x;simp only [proper_reading_connection];rfl
  have minus : (fun x=>(properOrbitReading Y S x).connection x-(properOrbitReading D T x).connection x)=fun x=> -b x:=by
    funext x;rw [←plus];simp
  intro p h
  change fluxDiv (properRowSymbol S T Y D) _ z=S.scale*properRowSource S T Y D _ _ z at p
  change fluxDiv (properRowSymbol T S D Y) _ z=T.scale*properRowSource T S D Y _ _ z at h
  rw [plus] at p;rw [minus,neg_flux_div] at h
  exact ⟨p,neg_eq_iff_eq_neg.mp h⟩

/-- The fixed physical slopes, actual marked matches and the spiral tangent
supply all three equations with every fixed derivative estimate on one
common disk, including both inhomogeneous pressure rows. -/
theorem proper_tangent_three_equations {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    properThreeEquationControl Q m Y D kp km := by
  obtain ⟨r,pr,rows⟩:=proper_physical_planar_rows Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨R,pR,van,K,curlEq,curlJets⟩:=proper_tangent_phase_control Q pos inj nz a m Y D small cu cv
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let src:=sourceSectionDevelopment m B 0 0 nz;let tgt:=targetSectionDevelopment m B 0 0
  have nn (v : V) (ne : v≠0) : 0<dot v v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun eq=>ne (dotProduct_self_eq_zero.mp eq.symm))
  have mn : m.M≠0:=by intro eq;have v:=m.volume;rw [eq,mul_zero,zero_mul] at v;norm_num at v
  obtain ⟨Ns,bs⟩:=proper_spiral_ruler_bounds src Y cu small (fun k=>(B.jets k).1) (nn _ Q.material_nonzero) one_ne_zero
  obtain ⟨Nt,bt⟩:=proper_spiral_ruler_bounds tgt D cv small (fun k=>(B.jets k).2) (nn _ Q.spatial_nonzero) mn
  obtain ⟨J,hJ⟩:=eventually_atTop.mp rows
  let N:=J+K+Ns+Nt
  let ρ:=min B.radius (min r R)
  have subB : ball m.label ρ⊆ball m.label B.radius:=ball_subset_ball (min_le_left ..)
  have subr : ball m.label ρ⊆ball m.label r:=ball_subset_ball ((min_le_right ..).trans (min_le_left ..))
  have subR : ball m.label ρ⊆ball m.label R:=ball_subset_ball ((min_le_right ..).trans (min_le_right ..))
  have kN : K≤N:=by dsimp [N];omega
  have aB:=bs N (by dsimp [N];omega);have bB:=bt N (by dsimp [N];omega)
  refine ⟨ρ,lt_min B.positive (lt_min pr pR),fun z hz=>van z (subR hz),N,?_,?_⟩
  · intro n hn z hz
    have row:=hJ n (by dsimp [N] at hn;omega) z (subr hz)
    have first:=curlEq (n-K) z (subR hz)
    rw [Nat.sub_add_cancel (kN.trans hn)] at first
    exact ⟨first,proper_signed_rows Q m.toMarkedCylinder Y D kp km n z row.1 row.2⟩
  · intro k
    have shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → P → E}
        (jet : UniformJets k (ball m.label B.radius) u) : UniformJets k (ball m.label ρ) u:=
      proper_jet_restriction (f:=u) subB (le_refl 0) jet
    exact ⟨proper_jet_restriction subR kN (curlJets k).1,proper_jet_restriction subR kN (curlJets k).2,
      shrink (proper_symbol_jets isOpen_ball aB bB k),
      shrink (proper_symbol_jets isOpen_ball bB aB k),
      shrink (proper_source_jets isOpen_ball aB bB kp (diagonal d).trace k),
      shrink (proper_source_jets isOpen_ball bB aB km (diagonal d).adjugate.trace k)⟩

end
end Ericksen.Plane.Dilation
