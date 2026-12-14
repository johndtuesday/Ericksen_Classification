import Ericksen.ConePhysicalShell
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OneTwist Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A specified continuous unit tangent spanning the null line agrees
with the measured frame up to a single sign throughout the germ. -/
theorem ruling_specified_direction {e : Fin 3→V→V} {W : V→V} {k : V→ℝ} {x : V}
    (dw : ContinuousAt W x) (de : ContinuousAt (e 0) x)
    (h : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1) ∧ k q≠0 ∧
      Tilt.dir (e 0) (e 2) q=0 ∧ Tilt.dir (e 1) (e 2) q=k q • e 1 q ∧
      dot (W q) (W q)=1 ∧ dot (W q) (e 2 q)=0 ∧ Tilt.dir W (e 2) q=0) :
    ∃ σ : ℝ,(σ=1 ∨ σ= -1) ∧ ∀ᶠ q in 𝓝 x,W q=σ • e 0 q := by
  let a:=fun q=>dot (W q) (e 0 q)
  have read : ∀ᶠ q in 𝓝 x,W q=a q • e 0 q ∧ (a q)^2=1 := by
    filter_upwards [h] with q z
    exact ruling_unit_kernel_sign (A:=fderiv ℝ (e 2) q) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
  have ct : ContinuousAt a x:=by
    have h (i : Fin 3):=(continuousAt_pi.mp dw i).mul (continuousAt_pi.mp de i)
    simpa only [a,dot,Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)
  have fixed:=ruling_orientation_germ ct (read.mono fun _ z=>z.2)
  refine ⟨a x,?_,(read.and fixed).mono fun _ ⟨z,f⟩=>f ▸ z.1⟩
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using read.self_of_nhds.2)

/-- In the parallel case a fixed Cartesian unit vector belongs to the
measured repeated plane. The radial alternative retains both actual
centers, the measured projector, and the original pressure. -/
def physicalConeAlternative (A : V→Mat) (F : V→V) (m s t : ℝ) (x : V) : Prop :=
  (∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 x,(simpleLineProjector m s (A q)).mulVec d=0) ∨
  (0<t ∧ t≠1 ∧ ∃ (T n : V→V) (k p : V→ℝ) (c c' : V),ContDiffAt ℝ 2 T x ∧ ContDiffAt ℝ 2 n x ∧
    ContDiffAt ℝ 2 k x ∧ ContDiffAt ℝ 3 F x ∧ pressureBalances (Tilt.tensor n n) p x ∧
    (∀ᶠ q in 𝓝 x,simpleLineProjector m s (A q)=vecMulVec (n q) (n q) ∧
      dot (T q) (T q)=1 ∧ dot (n q) (n q)=1 ∧ dot (n q) (T q)=0 ∧ k q=vectorDiv n q) ∧ coneShellGerm F T n k p t x c c')

/-- The Lemma C.3 alternatives feed into the cone and angular-pressure
measurements of Lemma C.4 for the given uniaxial development. -/
theorem physical_cone_of_ruling {A : V→Mat} {Φ : V→V} {m s a b : ℝ} {x : V}
    (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x)
    (met : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q))
    (alt : physicalRulingAlternative A m s x) :
    physicalConeAlternative A (fun q=>(Real.sqrt a)⁻¹ • Φ q) m s (Real.sqrt (b/a)) x := by
  obtain ⟨D,T,n,k,h,p,sd,st,sn,sk,_,pr,f,par|rad⟩:=alt
  · left
    refine ⟨D x,f.self_of_nhds.1 0 0,?_⟩
    filter_upwards [par.2,f] with q z fr
    rw [←z.2,fr.2.1,line_dyad_action,show dot (n q) (D q)=0 from fr.1 2 0,zero_smul]
  · obtain ⟨_,c,ε,sign,r⟩:=rad
    obtain ⟨pt,dt,sf,metric⟩:=normalize_double_gram pa pb ab reg ((met.and f).mono fun _ ⟨g,z⟩=>g.trans (by rw [z.2.1]))
    let e : Fin 3→V→V:=![D,T,n]
    have grain (q : V) : (fun i=>e i q)=![D q,T q,n q]:=by funext i;fin_cases i <;> rfl
    have se (i) : ContDiffAt ℝ 2 (e i) x:=by fin_cases i <;> first | exact sd | exact st | exact sn
    obtain ⟨c',shell⟩:=cone_shell_of_radial_frame (k:=k) (b:=h) (c:=c) se (sf.of_le (by decide)) pt pr
      (f.mono fun q z=>⟨grain q ▸ z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.2⟩) (by
        filter_upwards [r] with q z
        exact ⟨z.1,z.2.1 ▸ div_ne_zero (by rcases sign with eq|eq <;> rw [eq] <;> norm_num) z.1.ne',z.2.2⟩) metric
    refine Or.inr ⟨pt,dt,T,n,k,p,c,c',st,sn,sk,sf,pr,?_,shell⟩
    have gr : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1):=f.mono fun q z=>grain q ▸ z.1
    filter_upwards [f,gr.eventually_nhds,Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide))] with q z g u
    exact ⟨z.2.1,z.1 1 1,z.1 2 2,z.1 2 1,(cone_principal_divergence (fun i=>(u i).differentiableAt (by decide)) g z.2.2.2.1 z.2.2.2.2.1).symm⟩

/-- Both spatial and material nonplanar marks at the same fixed physical
spectrum satisfy the parallel-line or measured radial-shell alternative. -/
theorem physical_paired_cone_alternatives (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧ spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) :
    (nonplanarProjector (spatialB c) m s (placed c c.base.coords) →
      physicalConeAlternative (spatialB c) (fun q=>(Real.sqrt (m*s))⁻¹ • inverseCoord c q) m s (Real.sqrt (m^2/(m*s))) (placed c c.base.coords)) ∧
    (nonplanarProjector (pullMetric (placed c)) m s c.base.coords →
      physicalConeAlternative (pullMetric (placed c)) (fun q=>(Real.sqrt m)⁻¹ • placed c q) m s (Real.sqrt (s/m)) c.base.coords) := by
  obtain ⟨sp,ma⟩:=physical_paired_ruling_alternatives c inc pm ps ds spec
  constructor
  · intro active
    have hy:=c.mapsTo _ c.hasBase
    have reg : ContDiffAt ℝ ∞ (inverseCoord c) (placed c c.base.coords):=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
    apply physical_cone_of_ruling (mul_pos pm ps) (sq_pos_of_pos pm) _ (reg.of_le (by decide)) _ (sp active)
    · intro eq;apply ds;apply mul_left_cancel₀ pm.ne';nlinarith only [eq]
    · filter_upwards [spec,inverse_gram_strain_germ c inc.1] with y ⟨U,g,h⟩ a
      exact a.trans (adjugate_double_strain ds g h)
  · intro active
    have reg : ContDiffAt ℝ ∞ (placed c) c.base.coords:=c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)
    exact physical_cone_of_ruling pm ps ds (reg.of_le (by decide)) (Filter.Eventually.of_forall fun y=>reconstruct_line_strain m s ds _) (ma active)

end
end Ericksen.Repeated
