import Ericksen.ProperPoleStrain
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Oriented spatial area derivative of the actual developing chart, with
the two material axes retained in the supplied order. -/
def properPoleArea (K : PartialHomeomorph V V) (i j : Fin 3) (y : V) :=
  pd i (fun z=>K z 1) y*pd j (fun z=>K z 2) y-pd j (fun z=>K z 1) y*pd i (fun z=>K z 2) y

/-- The spatial determinant divided by the material leaf area has the
constant signed value e/g on the whole moving chart. -/
theorem centered_pole_area {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ y in 𝓝 p,properPoleArea K i j y=e/g*(netLapse L i y*netLapse L j y) := by
  obtain ⟨_,_,fw,_,se,sf,pg,weight,_,_,time,rows⟩:=chart
  filter_upwards [rows,fw.eventually_analyticAt,((continuous_apply n).continuousAt (x:=p)).tendsto.eventually time] with y r af ht
  have col (k a) : pd k (fun z=>K z a) y=fderiv ℝ (K : V → V) y (basisVector k) a :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp af.differentiableAt.hasFDerivAt a).fderiv) _
  have u:=(r.2.2.2.2 (basisVector i) (by simp [basisVector,ni,ni.symm])).1
  have v:=(r.2.2.2.2 (basisVector j) (by simp [basisVector,nj,nj.symm])).1
  unfold properPoleArea; simp_rw [col];rw [u,v]
  simp [basisVector,ij,ij.symm]
  have norm:=r.2.1
  change t i*(netLapseForm L n i y)^2+t j*(netLapseForm L n j y)^2=e*(h (y n))^2 at norm
  field_simp [pg.ne',ht.1.ne']
  linear_combination g*netLapse L i y*netLapse L j y*norm

/-- The normalized radius times the signed area times the new clock rate
is constant, by the physical volume product in the principal coordinates. -/
theorem proper_clock_area_product {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ y in 𝓝 p,K y 1*properPoleArea K i j y*h (y n)=e/g := by
  have area:=centered_pole_area ij ni nj chart
  obtain ⟨placed,_,_,_,_,_,_,_,_,_,time,_⟩:=chart
  filter_upwards [area,phys.2.2,((continuous_apply n).continuousAt (x:=p)).tendsto.eventually time] with y det r ht
  have vol:=r.1;rw [net_sum_three_labels ij ni nj] at vol
  have unit : netLapse L i y*netLapse L j y*netLapse L n y=1 := by
    unfold netLapse;rw [←Real.exp_add,←Real.exp_add,vol,Real.exp_zero]
  rw [placed,det]
  change netLapse L n y/h (y n)*(e/g*(netLapse L i y*netLapse L j y))*h (y n)=e/g
  calc
    _ = e/g*(netLapse L i y*netLapse L j y*netLapse L n y) := by field_simp [ht.1.ne'];ring
    _ = _ := by rw [unit,mul_one]

/-- The time derivative of the spatial determinant is its value times
the developed velocity divergence and the clock derivative. -/
theorem proper_area_derivative {p : V} {n i j : Fin 3} {h : ℝ → ℝ} {K : PartialHomeomorph V V}
    (ni : n≠i) (nj : n≠j) (src : p∈K.source) (fw : AnalyticAt ℝ (K : V → V) p)
    (back : AnalyticAt ℝ K.symm (K p)) (ah : AnalyticAt ℝ h (p n)) (nh : h (p n)≠0)
    (time : ∀ v,fderiv ℝ (K : V → V) p v 0=h (p n)*v n) :
    let U:=properMaterialVelocity n h K
    pd n (properPoleArea K i j) p=h (p n)*properPoleArea K i j p*
      (pd 1 (U 1) (K p)+pd 2 (U 2) (K p)) := by
  intro U
  let q:=fun (k : Fin 3) (y : V)=>K y k
  have a (k) : AnalyticAt ℝ (q k) p:=((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp fw
  have d (m k) := (null_partial_analytic (a k) m).differentiableAt
  have col (m k) : fderiv ℝ (K : V → V) p (basisVector m) k=pd m (q k) p :=
    (DFunLike.congr_fun ((hasFDerivAt_pi'.mp fw.differentiableAt.hasFDerivAt k).fderiv) _).symm
  have entry (k m : Fin 3) (nm : n≠m) : pd n (pd m (q k)) p=h (p n)*
      (pd m (q 1) p*pd 1 (U k) (K p)+pd m (q 2) p*pd 2 (U k) (K p)) := by
    have hv : basisVector m n=0 := by simp [basisVector,nm,nm.symm]
    have jet:=pole_velocity_spatial_jet (k:=k) src fw back ah nh hv
    have t0 : fderiv ℝ (K : V → V) p (basisVector m) 0=0 := by rw [time,hv,mul_zero]
    rw [pole_tangent_read 0 1 2 (by decide) (by decide) (by decide) _ _ _ t0,col,col] at jet
    exact jet
  change pd n (fun y=>pd i (q 1) y*pd j (q 2) y-pd j (q 1) y*pd i (q 2) y) p=_
  rw [(null_partial_rules ((d i 1).mul (d j 2)) ((d j 1).mul (d i 2)) n).2.1,
    (null_partial_rules (d i 1) (d j 2) n).2.2,(null_partial_rules (d j 1) (d i 2) n).2.2,
    entry 1 i ni,entry 2 j nj,entry 1 j nj,entry 2 i ni]
  dsimp only [properPoleArea,q,U];ring

/-- The second equation of (N7) holds with its time-dependent right side
−h′/h². This allows the normalized clock to change between physical leaves. -/
theorem centered_pole_volume {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let U:=properMaterialVelocity n h K
    ∀ᶠ y in 𝓝 p,pd 1 (U 1) (K y)+pd 2 (U 2) (K y)+U 1 (K y)/(K y 1)=
      -deriv h (y n)/(h (y n))^2 := by
  intro U
  have const:=proper_clock_area_product ij ni nj phys chart
  obtain ⟨_,src,fw,back,se,_,pg,_,ah,_,time,rows⟩:=chart
  filter_upwards [K.open_source.mem_nhds src,fw.eventually_analyticAt,fw.continuousAt.tendsto.eventually back.eventually_analyticAt,
    ((continuous_apply n).continuousAt (x:=p)).tendsto.eventually (ah.eventually_analyticAt.and time),
    eventually_eventually_nhds.mpr const,rows] with y source forward inv clock near rr
  let A:=properPoleArea K i j
  let x:=fun z : V=>K z 1
  let H:=fun z : V=>h (z n)
  have a (m k) := null_partial_analytic (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp forward) m
  have ax : DifferentiableAt ℝ x y:=((ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).differentiableAt.comp y forward.differentiableAt)
  have ar : DifferentiableAt ℝ A y:=((a i 1).mul (a j 2) |>.sub ((a j 1).mul (a i 2))).differentiableAt
  have dH:=clock.1.differentiableAt.hasDerivAt.comp_hasFDerivAt y (ContinuousLinearMap.proj n : V →L[ℝ] ℝ).hasFDerivAt
  have read : pd n H y=deriv h (y n) := by
    change fderiv ℝ (h ∘ (ContinuousLinearMap.proj n : V →L[ℝ] ℝ)) y _=_
    rw [dH.fderiv];simp [basisVector]
  have dv:=proper_area_derivative (h:=h) ni nj source forward inv clock.1 clock.2.1.ne' rr.2.2.2.1
  have j:=pd_congr near n
  change pd n (fun z=>x z*A z*H z) y=pd n (fun _=>e/g) y at j
  rw [(null_partial_rules (f:=fun z=>x z*A z) (g:=H) (ax.mul ar) dH.differentiableAt n).2.2,(null_partial_rules ax ar n).2.2,read,
    show pd n A y=_ from dv] at j
  have nz : A y≠0 := by
    intro z;have s:=near.self_of_nhds
    change x y*A y*H y=e/g at s
    rw [z,mul_zero,zero_mul] at s
    have ne : e≠0:=by intro h0;rw [h0] at se;norm_num at se
    exact (div_ne_zero ne pg.ne') s.symm
  have u1 : U 1 (K y)=pd n x y/h (y n) := by simp only [U,properMaterialVelocity,Function.comp_apply,K.left_inv source];rfl
  have px : x y≠0:=rr.1.ne'
  rw [u1];change _+_/h (y n)/x y=_
  have z : pd n (fun _ : V=>e/g) y=0 := by simp [pd]
  rw [z] at j
  change (_*A y+x y*(h (y n)*A y*_))*h (y n)+x y*A y*deriv h (y n)=0 at j
  let D:=pd 1 (U 1) (K y)+pd 2 (U 2) (K y)
  have q : h (y n)^2*x y*D+h (y n)*pd n x y+x y*deriv h (y n)=0 := by
    apply (mul_eq_zero.mp (show A y*(h (y n)^2*x y*D+h (y n)*pd n x y+x y*deriv h (y n))=0 by
      dsimp only [D,U,A] at *;linear_combination j)).resolve_left nz
  change D+pd n x y/h (y n)/x y=_
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 clock.2.1.ne') px)
  calc
    _ = h (y n)^2*x y*D+h (y n)*pd n x y := by field_simp [clock.2.1.ne',px];ring
    _ = -(x y*deriv h (y n)) := by linarith only [q]
    _ = _ := by field_simp [clock.2.1.ne'];ring
end
end Ericksen.OneTwist
