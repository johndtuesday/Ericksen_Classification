import Ericksen.ProperPoleVelocity
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- On the actual fixed-time leaf, a finite family of Cartesian Euler
equations yields homogeneous profiles on one open radius–slope rectangle
containing the mark. The marked radius can be any positive value. -/
theorem pole_common_ray_profiles {ι : Type*} [Finite ι] {H : ι → V → ℝ} {w : ι → ℝ} {p : V}
    (positive : 0<p 1) (an : ∀ k,AnalyticAt ℝ (H k) p)
    (eqs : ∀ k,∀ᶠ y in 𝓝 p,fderiv ℝ (H k) y (![0,y 1,y 2] : V)=w k*H k y) :
    ∃ a b l u : ℝ,0<a ∧ p 1∈Ioo a b ∧ p 2/p 1∈Ioo l u ∧
      ∀ k,∀ r∈Ioo a b,∀ ξ∈Ioo l u,H k ![p 0,r,r*ξ]=
        r^(w k)*(H k ![p 0,p 1,p 1*ξ]/(p 1)^(w k)) := by
  let E:=fun v : ℝ×ℝ=>(![p 0,v.1,v.1*v.2] : V)
  have ct : Continuous E := by apply continuous_pi;intro i;fin_cases i <;> first | exact continuous_const | exact continuous_fst | exact continuous_fst.mul continuous_snd
  have hit : E (p 1,p 2/p 1)=p := by funext k;fin_cases k <;> simp [E]; field_simp [positive.ne']
  have lim := ct.continuousAt (x:=(p 1,p 2/p 1)) |>.tendsto
  rw [hit] at lim
  have near:= lim.eventually
    (eventually_all.mpr fun k=>(an k).eventually_analyticAt.and (eqs k))
  obtain ⟨I,hi,J,hj,sub⟩:=mem_nhds_prod_iff.mp near
  obtain ⟨a,b,hr0,small⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hi (Ioi_mem_nhds (show p 1/2<p 1 by linarith)))
  obtain ⟨l,u,hs0,slopes⟩:=mem_nhds_iff_exists_Ioo_subset.mp hj
  let a':=max a (p 1/2)
  have hr : p 1∈Ioo a' b:=⟨max_lt hr0.1 (by linarith),hr0.2⟩
  have ap : 0<a':=lt_of_lt_of_le (by linarith : 0<p 1/2) (le_max_right ..)
  refine ⟨a',b,l,u,ap,hr,hs0,?_⟩
  intro k r hR ξ hξ
  have jet (s) (hs : s∈Ioo a' b) :
      HasDerivAt (fun t=>H k ![p 0,t,t*ξ]) (w k*H k ![p 0,s,s*ξ]/s) s := by
    have hs' : s∈Ioo a b:=⟨(le_max_left ..).trans_lt hs.1,hs.2⟩
    have obs:=sub (show (s,ξ)∈I ×ˢ J from ⟨(small hs').1,slopes hξ⟩) k
    have line : HasDerivAt (fun t : ℝ=>(![p 0,t,t*ξ] : V)) (![0,1,ξ] : V) s := by
      apply hasDerivAt_pi.mpr;intro j;fin_cases j
      exact hasDerivAt_const s _
      exact hasDerivAt_id' s
      simpa using (hasDerivAt_id' s).mul_const ξ
    apply (obs.1.differentiableAt.hasFDerivAt.comp_hasDerivAt s line).congr_deriv
    apply (eq_div_iff (ap.trans hs.1).ne').mpr
    have vec : s • (![0,1,ξ] : V)= (![0,s,s*ξ] : V) := by funext j;fin_cases j <;> simp
    rw [mul_comm]; change s • (fderiv ℝ (H k) (E (s,ξ)) (![0,1,ξ] : V))=_
    rw [←map_smul,vec];exact obs.2
  have norm:=proper_leaf_euler_ray ap.le jet hR hr
  exact ((div_eq_iff (Real.rpow_pos_of_pos (ap.trans hR.1) _).ne').mp norm).trans (mul_comm _ _)

/-- Both measured velocity components are degree one on the same rectangle
of a fixed-time developed leaf; the slice is anchored at the physical radius. -/
theorem centered_pole_velocity_profiles {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let z:=K p
    let Vc:=fun k : Fin 2=>properMaterialVelocity n h K (![1,2] k)
    ∃ a b l u : ℝ,0<a ∧ z 1∈Ioo a b ∧ z 2/z 1∈Ioo l u ∧
      ∀ k,∀ r∈Ioo a b,∀ ξ∈Ioo l u,Vc k ![z 0,r,r*ξ]=r*(Vc k ![z 0,z 1,z 1*ξ]/z 1) := by
  intro z Vc
  have rate (k : Fin 2) := centered_pole_velocity_euler phys chart (k:=![1,2] k) (by fin_cases k <;> decide)
  have pos:=chart.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds.1
  simpa only [Real.rpow_one] using pole_common_ray_profiles (H:=Vc) (w:=fun _=>1) pos
    (fun k=>(rate k).1) (fun k=>(rate k).2.mono fun _ j=>by simpa only [one_mul] using j)

end
end Ericksen.OneTwist
