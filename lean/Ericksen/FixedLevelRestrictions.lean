import Ericksen.PhysicalShapeCompatibility
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The first two scalar line readings on a fixed invariant layer are the
Cartesian coordinate partials of the extended field at the same particle. -/
theorem fixed_level_partials {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : V → E} {u s t : ℝ} (df : DifferentiableAt ℝ F (![s,t,u] : V)) :
    let f:=fun a b=>F (![a,b,u] : V)
    HasDerivAt (fun a=>f a t) (pd 0 F ![s,t,u]) s ∧ HasDerivAt (f s) (pd 1 F ![s,t,u]) t := by
  intro f
  have a : HasDerivAt (fun v : ℝ=>(![v,t,u] : V)) (basisVector 0) s := by
    apply hasDerivAt_pi.mpr; intro i;fin_cases i <;> simp [basisVector,hasDerivAt_const,hasDerivAt_id] <;> exact hasDerivAt_id _
  have b : HasDerivAt (fun v : ℝ=>(![s,v,u] : V)) (basisVector 1) t := by
    apply hasDerivAt_pi.mpr; intro i;fin_cases i <;> simp [basisVector,hasDerivAt_const,hasDerivAt_id] <;> exact hasDerivAt_id _
  exact ⟨df.hasFDerivAt.comp_hasDerivAt s a,df.hasFDerivAt.comp_hasDerivAt t b⟩

/-- The second xi derivative from the rectangle calculation is the actual
second Cartesian partial, with differentiability of the first reading. -/
theorem fixed_level_second {F : V → ℝ} {u s t : ℝ} (sf : ContDiffAt ℝ 2 F (![s,t,u] : V)) :
    let f:=fun a b=>F (![a,b,u] : V)
    HasDerivAt (fun v=>leafXi f v t) (pd 0 (pd 0 F) ![s,t,u]) s := by
  intro f
  have c : Continuous (fun v : ℝ=>(![v,t,u] : V)) := by
    apply continuous_pi;intro i;fin_cases i;exact continuous_id;exact continuous_const;exact continuous_const
  have eq : (fun v=>leafXi f v t) =ᶠ[𝓝 s] fun v=>pd 0 F ![v,t,u] := by
    filter_upwards [(c.tendsto s).eventually (sf.eventually (by decide))] with v h
    exact (fixed_level_partials (h.differentiableAt (by decide))).1.deriv
  exact (fixed_level_partials ((normal_pd_regular (k:=1) sf 0).differentiableAt (by decide))).1.congr_of_eventuallyEq eq

/-- The six Cartesian readings on a neighborhood inside a single level
give an actual connected open coordinate rectangle carrying both surface systems. -/
theorem rectangle_of_cartesian_rows {u q : ℝ} {s t : ℝ} {G α τ ℓ : V → ℝ}
    (sG : ContDiffAt ℝ 2 G (![s,t,u] : V)) (sα : ContDiffAt ℝ 1 α ![s,t,u])
    (sτ : ContDiffAt ℝ 1 τ ![s,t,u]) (sℓ : ContDiffAt ℝ 1 ℓ ![s,t,u])
    (data : ∀ᶠ y in 𝓝 (![s,t,u] : V),y 2=u → 0<G y ∧ pd 0 α y=0 ∧ pairedCartesianRows u q G α τ ℓ y) :
    ∃ r : ℝ,0<r ∧ twoLeafMeasurements (Metric.ball s r) (Metric.ball t r) u q
      (fun a b=>G ![a,b,u]) (fun a b=>α ![a,b,u]) (fun a b=>τ ![a,b,u]) (fun a b=>ℓ ![a,b,u]) := by
  have near:=data.and ((sG.eventually (by decide)).and ((sα.eventually (by decide)).and ((sτ.eventually (by decide)).and (sℓ.eventually (by decide)))))
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨r,pr,?_⟩
  intro a ha b hb
  let y : V:=![a,b,u]
  have mem : y∈Metric.ball (![s,t,u] : V) r := by
    apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
    exact ha
    exact hb
    simpa [y] using pr
  obtain ⟨h,dg,da,db,dh⟩:=sub mem
  obtain ⟨pg,zero,c1,c2,c3,c4,g1,g2⟩:=h rfl
  let R:=Real.sqrt u
  let B:=fun w=>τ w/u+(u^3-1)/(2*u)*α w
  let H:=fun w=>R*(ℓ w+G w/(2*u))
  have der (f : V → ℝ) (d : DifferentiableAt ℝ f y) := fixed_level_partials (s:=a) (t:=b) (u:=u) d
  have gg:=der G (dg.differentiableAt (by decide))
  have aa:=der α (da.differentiableAt (by decide))
  have tt:=der τ (db.differentiableAt (by decide))
  have ll:=der ℓ (dh.differentiableAt (by decide))
  have scale {f : V → ℝ} (d : DifferentiableAt ℝ f y) (c : ℝ) : DifferentiableAt ℝ (fun x=>f x/c) y := by simpa only [div_eq_mul_inv] using d.mul_const c⁻¹
  have bb:=der B ((scale (db.differentiableAt (by decide)) u).add ((da.differentiableAt (by decide)).const_mul _))
  have hh:=der H (((dh.differentiableAt (by decide)).add (scale (dg.differentiableAt (by decide)) _)).const_mul R)
  have sec:=fixed_level_second (s:=a) (t:=b) dg
  refine ⟨pg,?_,?_,aa.1.deriv.trans zero,?_,?_,?_,?_,?_,?_⟩
  · intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    exact gg.1.differentiableAt
    exact aa.1.differentiableAt
    exact tt.1.differentiableAt
    exact ll.1.differentiableAt
    exact sec.differentiableAt
  · intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    exact gg.2.differentiableAt
    exact aa.2.differentiableAt
    exact tt.2.differentiableAt
  · unfold leafXi leafEta;rw [tt.1.deriv,gg.1.deriv,gg.2.deriv];exact c1
  · unfold leafXi leafEta;rw [ll.1.deriv,tt.2.deriv,gg.1.deriv];exact c2
  · change _*deriv (fun v=>B ![v,b,u]) a+2*deriv (fun v=>G ![v,b,u]) a*_= _*deriv (fun v=>G ![a,v,u]) b
    rw [bb.1.deriv,gg.1.deriv,gg.2.deriv];exact c3
  · change _*deriv (fun v=>H ![v,b,u]) a=_*deriv (fun v=>B ![a,v,u]) b+deriv (fun v=>G ![v,b,u]) a*_
    rw [hh.1.deriv,bb.2.deriv,gg.1.deriv];exact c4
  · change _= -deriv _ a;rw [sec.deriv];exact g1
  · change _= -deriv _ a;rw [sec.deriv];exact g2
end
end Ericksen.Variable
