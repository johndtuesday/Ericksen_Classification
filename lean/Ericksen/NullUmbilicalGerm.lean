import Ericksen.NullCurvedPatch
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The pure height Hessian of a germ in the separated form (N2) is the
ordinary second derivative of the vertical profile divided by sqrt(x). -/
theorem null_separated_height_jet {w : V → ℝ} {k : ℝ → ℝ} {P Q : ℝ × ℝ → ℝ} {y : V}
    (aw : AnalyticAt ℝ w y) (ap : AnalyticAt ℝ P (y 0,y 2))
    (shape : ∀ᶠ u in 𝓝 y,w u=k (u 0)*u 2/u 1+P (u 0,u 2)/Real.sqrt (u 1)+Q (u 0,u 1)) :
    pd 2 (pd 2 w) y=deriv (deriv (fun z=>P (y 0,z))) (y 2)/Real.sqrt (y 1) := by
  let t:=y 0;let x:=y 1;let z:=y 2
  have hit : (![t,x,z] : V)=y := by funext i;fin_cases i <;> rfl
  let A:=fun s=>P (t,s)
  have reg:=null_profile_slice_regularity ap
  have lim : Tendsto (fun s : ℝ=>(![t,x,s] : V)) (𝓝 z) (𝓝 y) := hit ▸ (null_spatial_lines t x z).2.tendsto
  have eq : (fun s=>w ![t,x,s]) =ᶠ[𝓝 z] fun s=>k t*s/x+A s/Real.sqrt x+Q (t,x) := lim.eventually shape
  have first : (fun s=>deriv (fun r=>w ![t,x,r]) s) =ᶠ[𝓝 z] fun s=>k t/x+deriv A s/Real.sqrt x := by
    filter_upwards [eventually_eventually_nhds.mpr eq,reg.1.eventually_analyticAt] with s e a
    have h:=((((hasDerivAt_id' s).const_mul (k t)).div_const x).add (a.differentiableAt.hasDerivAt.div_const (Real.sqrt x))).add_const (Q (t,x))
    have localEq : (fun r=>w ![t,x,r]) =ᶠ[𝓝 s] fun r=>k t*r/x+A r/Real.sqrt x+Q (t,x) := e
    exact localEq.deriv_eq.trans (by simpa [A] using h.deriv)
  have ss:=((reg.2.1.differentiableAt.hasDerivAt.div_const (Real.sqrt x)).const_add (k t/x)).deriv
  have jet := (null_slice_hessians (hit.symm ▸ aw : AnalyticAt ℝ w ![t,x,z])).2
  rw [hit] at jet
  exact jet.symm.trans (first.deriv_eq.trans ss)

/-- The curved-profile exclusion holds after recentering at every nearby
point. Consequently both pure spatial Hessian entries vanish on the same
germ when the spectral vertical component is nowhere zero. -/
theorem null_pure_hessians_vanish {w U : V → ℝ} {k : ℝ → ℝ} {P Q : ℝ × ℝ → ℝ} {p : V} {ν : ℝ}
    (pos : 0<p 1) (gap : ν≠0) (aw : AnalyticAt ℝ w p) (au : AnalyticAt ℝ U p)
    (ak : AnalyticAt ℝ k (p 0)) (ap : AnalyticAt ℝ P (p 0,p 2)) (aq : AnalyticAt ℝ Q (p 0,p 1))
    (un : ∀ᶠ y in 𝓝 p,U y≠0)
    (eq : ∀ᶠ y in 𝓝 p,w y=k (y 0)*y 2/y 1+P (y 0,y 2)/Real.sqrt (y 1)+Q (y 0,y 1) ∧
      (U y)^2*pd 1 (pd 1 w) y=ν*pd 2 (pd 2 w) y ∧ ∀ i : Fin 3,i≠0 →
        pd i (pd 2 (nullDevelopedSource w k)) y+pd 2 w y*pd i (pd 2 w) y=pd i U y/2) :
    ∀ᶠ y in 𝓝 p,pd 1 (pd 1 w) y=0 ∧ pd 2 (pd 2 w) y=0 := by
  have pp : ContinuousAt (fun y : V=>(y 0,y 2)) p := (continuousAt_apply 0 p).prodMk (continuousAt_apply 2 p)
  have qq : ContinuousAt (fun y : V=>(y 0,y 1)) p := (continuousAt_apply 0 p).prodMk (continuousAt_apply 1 p)
  filter_upwards [eventually_eventually_nhds.mpr eq,un,aw.eventually_analyticAt,au.eventually_analyticAt,
    pp.tendsto.eventually ap.eventually_analyticAt,qq.tendsto.eventually aq.eventually_analyticAt,
    (continuousAt_apply 0 p).tendsto.eventually ak.eventually_analyticAt,
    (continuousAt_apply 1 p).eventually (lt_mem_nhds pos)] with y e nz h a b c kreg positive
  have flat:=null_curved_profile_excluded positive gap h a kreg b c e
  have zz:=null_separated_height_jet h b (e.mono fun _ j=>j.1)
  rw [flat,zero_div] at zz
  have xx:=e.self_of_nhds.2.1;rw [zz,mul_zero] at xx
  exact ⟨(mul_eq_zero.mp xx).resolve_left (pow_ne_zero 2 nz),zz⟩

/-- A vanishing diagonal product of the lowered shape forces equality
of the two actual principal shape rates by the null-basis gap identity. -/
theorem null_shape_umbilical {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (ch : isMovingMiddlePoleChart L t p Z K)
    (zero : ∀ᶠ y in 𝓝 (K p),developedNullShape L t K 2 2 y=0) :
    netShapeRate L 1 0 =ᶠ[𝓝 p] netShapeRate L 1 2 := by
  have lim:=ch.2.2.1.continuousAt.tendsto
  filter_upwards [lim.eventually ((null_inverse_pairings ch).and zero),K.open_source.mem_nhds ch.2.1] with o both mem
  let y:=K o;let H:=fun i=>nullInverseColumn K i y
  let a:=poleLeafWeight L t 0 o;let b:=poleLeafWeight L t 2 o;let S:=netShapeRate L 1
  have hit:=K.left_inv mem
  have xx : a*(H 1 0)^2+b*(H 1 2)^2=0 := by simpa [a,b,H,y,hit,basisVector,pow_two,mul_assoc] using both.1.2 1 1 (by decide) (by decide)
  have zz : a*(H 2 0)^2+b*(H 2 2)^2=0 := by simpa [a,b,H,y,hit,basisVector,pow_two,mul_assoc] using both.1.2 2 2 (by decide) (by decide)
  have xz : a*H 1 0*H 2 0+b*H 1 2*H 2 2=1 := by simpa [a,b,H,y,hit,basisVector] using both.1.2 1 2 (by decide) (by decide)
  have shape : S 0 o*a*(H 2 0)^2+S 2 o*b*(H 2 2)^2=0 := by
    simpa [S,a,b,H,y,poleLeafWeight,developedNullShape,nullInverseColumn,hit,pow_two,div_eq_mul_inv,mul_assoc] using both.2
  have prod:=(null_binary_spectral_readings xx zz xz (S 0 o) (S 2 o) 0 0).2.1
  rw [shape,mul_zero] at prod
  change S 0 o=S 2 o
  nlinarith [sq_nonneg (S 0 o-S 2 o)]

end
end Ericksen.OneTwist
