import Ericksen.SingularPathAxisPair
import Ericksen.PrincipalVelocityEstimates
import Ericksen.NonremovablePoleAlignment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal

/-- A positive lower bound on the product with a nonnegative scale
tending to zero forces the other factor to tend to positive infinity. -/
theorem divergence_of_escape_scale {A : Type*} {l : Filter A} {B ε : A → ℝ} {w : ℝ}
    (pw : 0<w) (van : Tendsto ε l (𝓝 0)) (nn : ∀ᶠ t in l,0≤ε t)
    (large : ∀ᶠ t in l,w≤B t*ε t) : Tendsto B l atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  have zero : Tendsto (fun t=>M*ε t) l (𝓝 0):=by simpa using van.const_mul M
  filter_upwards [zero.eventually (isOpen_Iio.mem_nhds pw),large,nn] with t low hi nonneg
  exact le_of_not_gt fun bad=>(not_lt_of_ge (hi.trans (mul_le_mul_of_nonneg_right bad.le nonneg))) low

/-- Along any family of actual matched charts with divergent marked
brackets and convergent velocities, a nonzero limiting source velocity
forces the limiting squared-speed ratio to be an actual squared stretch. -/
theorem singular_speed_spectrum {A : Type*} {l : Filter A} [NeBot l] {d : V} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (f : A → BasedFrame d) (D Y : Generator 1)
    (law : ∀ᶠ t in l,∀ᶠ x in 𝓝 (f t).chart.base.coords,
      fderiv ℝ (placed (f t).chart) x (D.field x)=Y.field (placed (f t).chart x))
    (large : Tendsto (fun t=>‖brackets (f t).state‖) l atTop) {u v : V} (nz : u≠0)
    (cu : Tendsto (fun t=>D.field (f t).chart.base.coords) l (𝓝 u))
    (cv : Tendsto (fun t=>Y.field (f t).point) l (𝓝 v)) :
    ∃ i : Fin 3,d i=dot v v/dot u u := by
  let U (t : A):=D.field (f t).chart.base.coords
  let Z (t : A):=Y.field (f t).point
  let Q (t : A):=dot (Z t) (Z t)/dot (U t) (U t)
  let b:=dot v v/dot u u
  have pu : 0<dot u u:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun eq=>nz (dotProduct_self_eq_zero.mp eq.symm))
  have sqCont : Continuous (fun v : V=>dot v v):=continuous_id.matrix_dotProduct continuous_id
  have cq : Tendsto Q l (𝓝 b):=(sqCont.continuousAt.tendsto.comp cv).div (sqCont.continuousAt.tendsto.comp cu) pu.ne'
  have nv:=norm_pos_iff.mpr nz
  let m:=‖u‖/2
  have pm : 0<m:=half_pos nv
  have floor : ∀ᶠ t in l,m<readingLength (U t):=(cu.norm.eventually (isOpen_Ioi.mem_nhds (half_lt_self nv))).mono
    fun t h=>lt_of_lt_of_le h (sup_norm_le_readingLength _)
  let H:=stretchDifferenceBound d
  have pH : 0<H:=(stretch_difference_bound d 0 0).1
  suffices incl : b∈closure (range d) by
    rwa [(Set.finite_range d).isClosed.closure_eq] at incl
  apply Metric.mem_closure_iff.mpr
  intro ε pe
  let s:=Real.sqrt ((ε/2)/H)
  have ps : 0<s:=Real.sqrt_pos.mpr (div_pos (half_pos pe) pH)
  obtain ⟨δ,pδ,align⟩:=physical_uniform_alignment pos inj ps
  let h:=(similarityHS D+similarityHS Y)/(δ*m)
  have many:=large.eventually_gt_atTop (max 0 h)
  have near:=cq.eventually (ball_mem_nhds b (half_pos pe))
  obtain ⟨t,ht,fl,hL,here⟩:=(many.and (floor.and (law.and near))).exists
  have pp : 0<readingLength (U t):=pm.trans fl
  have B : 0<readingLength (brackets (f t).state):=((le_max_left ..).trans_lt ht).trans_le (sup_norm_le_readingLength _)
  have big : similarityHS D+similarityHS Y<δ*(readingLength (brackets (f t).state)*readingLength (U t)):=by
    have p:=((div_lt_iff₀ (mul_pos pδ pm)).mp ((le_max_right ..).trans_lt ht))
    calc
      _ < ‖brackets (f t).state‖*(δ*m):=p
      _ ≤ readingLength (brackets (f t).state)*(δ*readingLength (U t)):=by
        exact mul_le_mul (sup_norm_le_readingLength _) (mul_le_mul_of_nonneg_left fl.le pδ.le) (mul_pos pδ pm).le B.le
      _=_:=by ring
  obtain ⟨i,angle⟩:=align (f t) 1 D Y hL B pp big
  have err:=(physical_principal_errors (f t) pos inj (U t) pp i).2
  change |dot (fderiv ℝ _ _ (U t)) (fderiv ℝ _ _ (U t))/dot (U t) (U t)-d i|≤_ at err
  have hit : fderiv ℝ (placed (f t).chart) (f t).chart.base.coords (U t)=Z t:=hL.self_of_nhds
  rw [hit] at err
  have upper : dist (Q t) (d i)<ε/2:=by
    apply lt_of_le_of_lt err
    calc
      _ < H*s^2:=mul_lt_mul_of_pos_left (pow_lt_pow_left₀ angle (Real.sqrt_nonneg _) (by decide : 2≠0)) pH
      _=ε/2:=by rw [Real.sq_sqrt (div_nonneg (half_pos pe).le pH.le)];field_simp [pH.ne'];ring
  refine ⟨d i,⟨i,rfl⟩,?_⟩
  have d1:=dist_triangle b (Q t) (d i)
  rw [dist_comm b (Q t)] at d1
  change dist (Q t) b<ε/2 at here
  linarith
end
end Ericksen.Plane.Dilation
