import Ericksen.RuledLapseBend
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Return an assertion about physical points from a based open coordinate
chart to a neighborhood of its actual marked image. -/
theorem ruling_chart_returns {Y : PartialHomeomorph V V} {P : V→Prop} {x : V}
    (src : x∈Y.source) (g : ∀ᶠ y in 𝓝 x,P (Y y)) : ∀ᶠ q in 𝓝 (Y x),P q := by
  have t:=Y.map_source src
  have lim : Tendsto Y.symm (𝓝 (Y x)) (𝓝 x):=by simpa only [Y.left_inv src] using (Y.symm.continuousAt t).tendsto
  filter_upwards [lim.eventually g,Y.open_target.mem_nhds t] with q h hq
  rwa [Y.right_inv hq] at h

/-- Commuting the normal and ruling coordinate derivatives identifies the
ambient derivative of the ruling in the unit normal direction. -/
theorem ruling_physical_normal_bend {Y D n : V→V} {H : V→ℝ} {y : V} {b : ℝ}
    (sy : ContDiffAt ℝ 2 Y y) (dd : DifferentiableAt ℝ D (Y y)) (dn : DifferentiableAt ℝ n (Y y))
    (dh : DifferentiableAt ℝ H y) (pos : 0<H y)
    (vel : ∀ᶠ z in 𝓝 y,pd 0 Y z=H z • n (Y z) ∧ pd 1 Y z=D (Y z))
    (ker : Tilt.dir D n (Y y)=0) (bend : pd 1 H y=H y*b) :
    Tilt.dir n D (Y y)=b • n (Y y) := by
  have dy:=sy.differentiableAt (by decide)
  have pull (a : Fin 3) (f : V→V) (df : DifferentiableAt ℝ f (Y y)) :
      pd a (f ∘ Y) y=fderiv ℝ f (Y y) (pd a Y y):=by unfold pd;rw [fderiv_comp y df dy];rfl
  have h:=normal_pd_commute sy 0 1
  rw [pd_congr (vel.mono fun _ h=>h.2) 0,pd_congr (vel.mono fun _ h=>h.1) 1] at h
  change pd 0 (D ∘ Y) y=pd 1 (fun z=>H z • (n ∘ Y) z) y at h
  rw [normal_pd_smul dh (dn.comp y dy),pull 0 D dd,pull 1 n dn,vel.self_of_nhds.1,vel.self_of_nhds.2,map_smul,
    show fderiv ℝ n (Y y) (D (Y y))=0 from ker,smul_zero,add_zero,bend,←smul_smul] at h
  exact (smul_right_injective V pos.ne') h

/-- The three principal-frame readings imply the full Cartesian derivative
of the ruling for every test vector, with no chart coordinate left in the formula. -/
theorem ruling_all_directions {e : Fin 3→V} {J : V→L[ℝ]V} {b : ℝ}
    (fr : gram e (fun _=>1)) (r : J (e 0)=0) (v : J (e 1)=b • e 1) (n : J (e 2)=b • e 2) (w : V) :
    J w=b • (w-dot w (e 0) • e 0) := by
  have dec:=ruling_frame_expansion fr w
  conv_lhs => rw [dec,map_add,map_add,map_smul,map_smul,map_smul,r,v,n,smul_zero,zero_add]
  have diff : w-dot w (e 0) • e 0=dot w (e 1) • e 1+dot w (e 2) • e 2:=by rw [sub_eq_iff_eq_add];exact dec.trans (by abel)
  rw [diff,smul_add,smul_comm (dot w (e 1)) b,smul_comm (dot w (e 2)) b]

/-- A physical rank-one patch with the ruling differential expressed in
arbitrary Cartesian directions. The field is unit and belongs to the
measured repeated plane. The scalar bend has one continuous derivative. -/
def physicalRulingBend (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ (D : V→V) (b : V→ℝ),ContDiffAt ℝ 2 D x ∧ ContDiffAt ℝ 1 b x ∧
    (∃ (T n : V→V) (k : V→ℝ),ContDiffAt ℝ 2 T x ∧ ContDiffAt ℝ 2 n x ∧ ContDiffAt ℝ 2 k x ∧
      ∀ᶠ q in 𝓝 x,gram ![D q,T q,n q] (fun _=>1) ∧ simpleLineProjector m s (A q)=vecMulVec (n q) (n q) ∧
        k q≠0 ∧ Tilt.dir D n q=0 ∧ Tilt.dir T n q=k q • T q ∧ b q=dot (Tilt.dir T D q) (T q)) ∧
    ∀ᶠ q in 𝓝 x,dot (D q) (D q)=1 ∧ (simpleLineProjector m s (A q)).mulVec (D q)=0 ∧
      ∀ w : V,fderiv ℝ D q w=b q • (w-dot w (D q) • D q)

/-- The physical ruled chart yields the lapse-bend identity and the
Cartesian derivative law in the original development at its marked point. -/
theorem physical_bend_of_ruled_chart {A : V→Mat} {m s : ℝ} {x : V}
    (g : physicalRuledChart A m s x) : physicalRulingBend A m s x := by
  obtain ⟨e,p,Y,C,H,mark,src,_,sy,_,rank,sc,sh,se,bal,_,⟨k,sk,curv⟩,⟨h₀,h₁,_,_,hl⟩,⟨a₀,a₁,_,_,al⟩,data⟩:=g
  subst x
  let F:=ruledLeafArea (Y:V→V)
  let b (q : V):=dot (Tilt.dir (e 1) (e 0) q) (e 1 q)
  have sb : ContDiffAt ℝ 1 b (Y 0):=by
    have dir:=((se 0).fderiv_right (m:=1) (by decide)).clm_apply ((se 1).of_le (by decide : (1:WithTop ℕ∞)≤2))
    have term (i : Fin 3):=((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff.contDiffAt.comp _ dir).mul
      ((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff.contDiffAt.comp _ ((se 1).of_le (by decide : (1:WithTop ℕ∞)≤2)))
    simpa only [b,Tilt.dir,dot,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)
  have basic : ∀ᶠ y in 𝓝 (0:V),gram (fun i=>e i (Y y)) (fun _=>1) ∧ 0<H y ∧ pd 0 Y y=H y • e 2 (Y y) ∧ dot (e 2 (Y y)) (pd 2 Y y)=0 :=
    data.mono fun _ h=>⟨h.2.2.2.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  have frame:=ruling_chart_returns (P:=fun q=>gram (fun i=>e i q) (fun _=>1)) src (basic.mono fun _ h=>h.1)
  have projector:=ruling_chart_returns (P:=fun q=>simpleLineProjector m s (A q)=vecMulVec (e 2 q) (e 2 q)) src (data.mono fun _ h=>h.2.2.2.2.2.2.2.2)
  have press : pressureBalances (Tilt.tensor (e 2) (e 2)) p (Y 0):=pressure_of_stress_germ (projector.mono fun _ h=>h.symm) bal
  have rdata:=(basic.and al).mono fun _ ⟨h,f⟩=>And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro f.2.2 h.2.2.2)))
  have nc:=ruled_normal_chart rdata
  have l:=sy.continuousAt.tendsto
  have full:=(rdata.and (l.eventually curv)).mono fun _ ⟨h,k⟩=>And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2 (And.intro k.2.1 k.2.2.1)))))
  have ar:=ruled_area_clock_rate Y e H k sy rank (sh.of_le (by decide)) (fun i=>(se i).of_le (by decide)) full
  have jets : ∀ᶠ y in 𝓝 (0:V),DifferentiableAt ℝ F y ∧ pd 0 (fun z=>H z*F z) y=0 := by
    filter_upwards [sy.eventually (by decide),sh.eventually (by decide),l.eventually ((se 2).eventually (by decide)),full,
      clock_chart_immersion (sy.of_le (by decide)) rank,eventually_eventually_nhds.mpr nc,
      eventually_eventually_nhds.mpr (data.mono fun _ h=>h.2.2.2.2.1),l.eventually (eventually_eventually_nhds.mpr press)] with y ry rh rn f inj ch gauge pb
    have dy:=ry.differentiableAt (by decide);have dn:=rn.differentiableAt (by decide);have dh:=rh.differentiableAt (by decide)
    have pos:=(ruled_principal_trace dy dn inj f.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2.1 f.2.2.2.2.2.2).1
    exact ⟨(ruled_area_clock_trace ry (dn.comp y dy) dh ch inj pos).1,ruled_pressure_product ry dn dh ch inj pos gauge pb⟩
  have frozen:=ruling_freeze_axis (F:=fun z=>H z*F z) 0 ((jets.and (sh.eventually (by decide))).mono fun _ ⟨h,s⟩=>⟨(s.differentiableAt (by decide)).mul h.1,h.2⟩)
  have factors:=ruling_affine_factor_return (A:=F) (H:=H) (a:=a₀) (b:=a₁) (c:=h₀) (d:=h₁) (by
    filter_upwards [al,hl,basic,jets,frozen] with y a h g j f
    exact ⟨a.1,g.2.1,j.1.continuousAt,a.2.1,h,by simpa only [Function.comp_apply,mul_comm] using f⟩)
  have logfreeze:=ruling_factor_clock_freeze ((al.and jets).mono fun _ ⟨a,j⟩=>⟨a.1,j.1⟩) (factors.mono fun _ f=>f.1)
  let K (y : V):=H y*k (Y y)
  have lb : Tendsto (rulingErase 1) (𝓝 0) (𝓝 0):=by simpa using (rulingErase 1).continuous.tendsto (0:V)
  have arEq : pd 0 (Real.log ∘ F) =ᶠ[𝓝 (0:V)] K:=ar
  have eq : K =ᶠ[𝓝 0] K ∘ rulingErase 1:=arEq.symm.trans (logfreeze.trans (arEq.comp_tendsto lb))
  have kd : ∀ᶠ y in 𝓝 (0:V),DifferentiableAt ℝ K y:=by
    filter_upwards [sh.eventually (by decide),sy.eventually (by decide),l.eventually (sk.eventually (by decide))] with y rh ry rk
    exact (rh.differentiableAt (by decide)).mul ((rk.differentiableAt (by decide)).comp y (ry.differentiableAt (by decide)))
  have law : ∀ᶠ y in 𝓝 (0:V),Tilt.dir (e 2) (e 0) (Y y)=b (Y y) • e 2 (Y y):=by
    filter_upwards [eq.eventuallyEq_nhds,lb.eventually kd,sy.eventually (by decide),sh.eventually (by decide),l.eventually (sk.eventually (by decide)),
      l.eventually ((se 0).eventually (by decide)),l.eventually ((se 2).eventually (by decide)),l.eventually curv,rdata,eventually_eventually_nhds.mpr rdata] with y h d ry rh rk rd rn k g near
    have flat:=(pd_congr h 1).trans (ruling_erased_partial 1 d)
    have bend:=ruled_lapse_bend (b:=b) (ry.differentiableAt (by decide)) (rk.differentiableAt (by decide)) (rh.differentiableAt (by decide)) g.2.1 k.1 g.2.2.2.1 k.2.2.2 flat
    exact ruling_physical_normal_bend ry (rd.differentiableAt (by decide)) (rn.differentiableAt (by decide)) (rh.differentiableAt (by decide)) g.2.1 (near.mono fun _ f=>⟨f.2.2.1,f.2.2.2.1⟩) k.2.1 bend.2
  refine ⟨e 0,b,se 0,sb,?_,?_⟩
  · refine ⟨e 1,e 2,k,se 1,se 2,sk,?_⟩
    filter_upwards [frame,projector,curv] with q f pr h
    have perm : (![e 0 q,e 1 q,e 2 q] : Fin 3→V)=fun i=>e i q:=by funext i;fin_cases i <;> rfl
    exact ⟨perm.symm ▸ f,pr,h.1,h.2.1,h.2.2.1,rfl⟩
  filter_upwards [ruling_chart_returns (P:=fun q=>Tilt.dir (e 2) (e 0) q=b q • e 2 q) src law,projector,eventually_eventually_nhds.mpr frame,eventually_eventually_nhds.mpr curv,
    (se 2).eventually (by decide),Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide)),sk.eventually (by decide)] with q bend pr fr kr rn re rk
  have f:=fr.self_of_nhds
  have rates:=ruling_frame_rates rn (fun i=>(re i).differentiableAt (by decide)) (rk.differentiableAt (by decide)) kr.self_of_nhds.1 fr (kr.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
  refine ⟨f 0 0,?_,ruling_all_directions f (rates.1 0) rates.2.1 bend⟩
  rw [pr,line_dyad_action,show dot (e 2 q) (e 0 q)=0 from f 2 0,zero_smul]

end
end Ericksen.Repeated
