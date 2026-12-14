import Ericksen.RuledPressureProduct
import Ericksen.RepeatedRulingSlopes
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Freezing the clock or arclength retains the other two Cartesian labels. -/
theorem ruling_section_values (u v s : ℝ) :
    rulingErase 0 ![u,v,s]=![0,v,s] ∧ rulingErase 1 ![u,v,s]=![u,0,s] := by
  constructor <;> ext i <;> fin_cases i <;> simp [rulingErase,basisVector]

/-- On a common clock and arclength interval, two positive affine factors
whose product is clock independent have individually fixed normalized
profiles. Continuity of the physical first factor suffices and covers double roots. -/
theorem ruling_interval_factors {I : Set ℝ} {t : ℝ} {A H : ℝ→ℝ→ℝ} {a b c d : ℝ→ℝ}
    (conn : IsPreconnected I) (inside : I∈𝓝 (0:ℝ)) (ht : t∈I) (nz : t≠0)
    (ct : ∀ v∈I,ContinuousOn (fun u=>A u v) I)
    (data : ∀ u∈I,∀ v∈I,0<A u v ∧ 0<H u v ∧ A u v=a u+v*b u ∧ H u v=c u+v*d u ∧ A u v*H u v=A 0 v*H 0 v) :
    ∀ u∈I,∀ v∈I,A u v*A 0 0=A u 0*A 0 v ∧ H u v*H 0 0=H u 0*H 0 v := by
  have iz : (0:ℝ)∈I:=mem_of_mem_nhds inside
  have first (u) (hu : u∈I) : A u 0=a u ∧ H u 0=c u:=by simpa using And.intro (data u hu 0 iz).2.2.1 (data u hu 0 iz).2.2.2.1
  have pos (u) (hu : u∈I) : 0<a u ∧ 0<c u:=by rw [←(first u hu).1,←(first u hu).2];exact ⟨(data u hu 0 iz).1,(data u hu 0 iz).2.1⟩
  have init (u) (hu : u∈I) : a u*c u=a 0*c 0:=by simpa only [(first u hu).1,(first u hu).2,(first 0 iz).1,(first 0 iz).2] using (data u hu 0 iz).2.2.2.2
  have slopes : ContinuousOn (fun u=>b u/a u) I := by
    have sec:=((ct t ht).sub (ct 0 iz)).div ((ct 0 iz).mul continuousOn_const) (g:=fun u=>A u 0*t) (fun u hu=>mul_ne_zero (data u hu 0 iz).1.ne' nz)
    apply sec.congr
    intro u hu
    change b u/a u=(A u t-A u 0)/(A u 0*t)
    rw [(data u hu t ht).2.2.1,(first u hu).1];field_simp [(pos u hu).1.ne',nz];ring
  have factor (u v) (hu : u∈I) (hv : v∈I) :
      (1+b u/a u*v)*(1+d u/c u*v)=(A u v*H u v)/(a u*c u) := by
    rw [(data u hu v hv).2.2.1,(data u hu v hv).2.2.2.1];field_simp [(pos u hu).1.ne',(pos u hu).2.ne'];ring
  have keep:=ruling_slopes_constant (a:=fun u=>b u/a u) (b:=fun u=>d u/c u) conn iz slopes (by
    intro u hu; filter_upwards [inside] with v hv
    rw [factor u v hu hv,factor 0 v iz hv,init u hu,(data u hu v hv).2.2.2.2])
  intro u hu v hv
  obtain ⟨h,j⟩:=keep u hu
  have ak:= (div_eq_div_iff (pos u hu).1.ne' (pos 0 iz).1.ne').mp h
  have hk:= (div_eq_div_iff (pos u hu).2.ne' (pos 0 iz).2.ne').mp j
  obtain ⟨_,_,av,hv',_⟩:=data u hu v hv
  obtain ⟨_,_,a0,h0,_⟩:=data 0 iz v hv
  rw [av,a0,hv',h0,(first u hu).1,(first u hu).2,(first 0 iz).1,(first 0 iz).2]
  constructor
  · linear_combination v*ak
  · linear_combination v*hk

/-- A single open box works for all three labels in the physical
factorization. The coefficient functions need no supplied regularity. -/
theorem ruling_affine_factor_return {A H : V→ℝ} {a b c d : ℝ×ℝ→ℝ}
    (g : ∀ᶠ y in 𝓝 (0:V),0<A y ∧ 0<H y ∧ ContinuousAt A y ∧
      A y=a (y 0,y 2)+y 1*b (y 0,y 2) ∧ H y=c (y 0,y 2)+y 1*d (y 0,y 2) ∧
      A y*H y=A (rulingErase 0 y)*H (rulingErase 0 y)) :
    ∀ᶠ y in 𝓝 (0:V),let B:=rulingErase 1 y;let Z:=rulingErase 0
      A y*A (Z B)=A B*A (Z y) ∧ H y*H (Z B)=H B*H (Z y) := by
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp g
  let I:=Ioo (-r) r
  have iz : (0:ℝ)∈I:=⟨neg_lt_zero.mpr hr,hr⟩
  have inside : I∈𝓝 (0:ℝ):=isOpen_Ioo.mem_nhds iz
  have box (u v s : ℝ) (hu : u∈I) (hv : v∈I) (hs : s∈I) : (![u,v,s] : V)∈Metric.ball 0 r:=by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro i; fin_cases i <;> first | exact abs_lt.mpr hu | exact abs_lt.mpr hv | exact abs_lt.mpr hs
  have line (s v : ℝ) : Continuous (fun u : ℝ=>(![u,v,s] : V)):=by
    apply continuous_pi; intro i;fin_cases i <;> first | exact continuous_id | exact continuous_const
  have l (i : Fin 3) : ∀ᶠ y : V in 𝓝 0,y i∈I:=(continuous_apply i).continuousAt.tendsto.eventually inside
  filter_upwards [l 0,l 1,l 2] with y hu hv hs
  let F (u v : ℝ):=A ![u,v,y 2];let G (u v : ℝ):=H ![u,v,y 2]
  have result:=ruling_interval_factors (I:=I) (A:=F) (H:=G) (a:=fun u=>a (u,y 2)) (b:=fun u=>b (u,y 2))
    (c:=fun u=>c (u,y 2)) (d:=fun u=>d (u,y 2)) isPreconnected_Ioo inside (t:=r/2) (show r/2∈I from ⟨by linarith,by linarith⟩) (by positivity) (by
      intro v' h u h';exact ((ball (box u v' (y 2) h' h hs)).2.2.1.comp (f:=fun w : ℝ=>(![w,v',y 2] : V)) (line (y 2) v').continuousAt).continuousWithinAt) (by
      intro u h v' h';obtain ⟨p,q,_,j,k,e⟩:=ball (box u v' (y 2) h h' hs)
      rw [(ruling_section_values ..).1] at e;exact ⟨p,q,j,k,e⟩) (y 0) hu (y 1) hv
  have rec : y=![y 0,y 1,y 2]:=by ext i;fin_cases i <;> rfl
  simpa only [show rulingErase 1 y=![y 0,0,y 2] by conv_lhs => rw [rec,(ruling_section_values ..).2],
    show rulingErase 0 y=![0,y 1,y 2] by conv_lhs => rw [rec,(ruling_section_values ..).1],
    (ruling_section_values ..).1,←rec,F,G] using result

end
end Ericksen.Repeated
