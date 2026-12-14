import Ericksen.ProperSymbolLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.plane_symbol from Ericksen.TransverseRoots
open private Ericksen.Phase.norm_jets Ericksen.Phase.dot_jets from Ericksen.MeasuredJetBounds

/-- The two signed spiral symbols have a nonzero cross product of strictly
negative determinant. The conclusion allows either orientation for each plane. -/
theorem spiral_normal_regular {c s t M L} (w : SectionDevelopment c s 1 0) (h : SectionDevelopment c t M L)
    (nv : w.velocity≠0) (nt : h.velocity≠0) (mn : M≠0) (nf : L≠0 ∨ M^2≠1) :
    let N:=normal (spiralSymbol w h.velocity) (spiralSymbol h w.velocity)
    N≠0 ∧ discr N<0 := by
  classical
  have nn {v : V} (n : v≠0) : dot v v≠0:=fun e=>n (dotProduct_self_eq_zero.mp e)
  have area {s M L} (j : SectionDevelopment c s M L) (n : j.velocity≠0) :
      planeArea j.plane j.velocity≠0:=by
    intro e
    have sq:=j.area_sq
    rw [e,zero_pow (by decide : 2≠0)] at sq
    exact mul_ne_zero (pow_ne_zero _ j.positive.ne') (nn n) sq.symm
  let a:=planeArea w.plane w.velocity*dot h.velocity h.velocity/w.factor
  let b:=M*planeArea h.plane h.velocity*dot w.velocity w.velocity/(h.factor*M^2)
  have pa : a≠0:=div_ne_zero (mul_ne_zero (area w nv) (nn nt)) w.positive.ne'
  have pb : b≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero mn (area h nt)) (nn nv))
    (mul_ne_zero h.positive.ne' (pow_ne_zero _ mn))
  have sa : spiralSymbol w h.velocity=a • (![1,0,1]:Sym):=by
    unfold spiralSymbol
    rw [Ericksen.Phase.plane_symbol _ _ _ _ _ w.positive.ne' one_ne_zero];norm_num [a]
  have sb : spiralSymbol h w.velocity=b • ![M^2,-(L*M),1+L^2]:=by
    exact Ericksen.Phase.plane_symbol _ _ _ _ _ h.positive.ne' mn
  dsimp only;rw [sa,sb]
  have ne:=plane_symbol_independent pa pb mn nf
  refine ⟨ne,?_⟩
  let N:=normal (a • (![1,0,1]:Sym)) (b • ![M^2,-(L*M),1+L^2])
  have tr : N 2= -N 0:=by simp [N,normal,symbol,crossProduct] 
  change discr N<0
  unfold discr;rw [tr]
  by_contra! bad
  have z : N 0=0:=by nlinarith [sq_nonneg (N 1),sq_nonneg (N 0)]
  have y : N 1=0:=by rw [z] at bad;nlinarith [sq_nonneg (N 1)]
  apply ne;change N=0;funext i;fin_cases i
  · exact z
  · exact y
  · simpa [z] using tr

set_option maxHeartbeats 1500000 in
/-- Pointwise convergence to constant regular symbols and uniform first jets
give simultaneous lower margins for both denominators on the entire ball. -/
theorem proper_normal_margins {a b : ℕ → P → Sym} {p : P} {R : ℝ} {A B : Sym}
    (ha : UniformJets 1 (ball p R) a) (hb : UniformJets 1 (ball p R) b)
    (ca : ∀ z∈ball p R,Tendsto (fun n=>a n z) atTop (𝓝 A))
    (cb : ∀ z∈ball p R,Tendsto (fun n=>b n z) atTop (𝓝 B))
    (nn : normal A B≠0) (nd : discr (normal A B)≠0) :
    ∃ e f : ℝ,0<e ∧ 0<f ∧ ∀ᶠ n in atTop,∀ z∈ball p R,let N:=normal (a n z) (b n z)
      e≤|dot N N| ∧ f≤|discr N| := by
  let N:=fun n z=>normal (a n z) (b n z)
  let H:=normal A B
  have nc (n : Fin 3) := Ericksen.Phase.norm_jets isOpen_ball
    (fun i=>ha.map isOpen_ball (ContinuousLinearMap.proj i)) (fun i=>hb.map isOpen_ball (ContinuousLinearMap.proj i)) n
  have lim (z) (hz : z∈ball p R) : Tendsto (fun n=>N n z) atTop (𝓝 H):=by
    have sym {f : ℕ → Sym} {a : Sym} (h : Tendsto f atTop (𝓝 a)) (i : Fin 3) :
        Tendsto (fun n=>symbol (f n) i) atTop (𝓝 (symbol a i)):=by
      fin_cases i
      · exact tendsto_pi_nhds.mp h 0
      · exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp h 1)
      · exact tendsto_pi_nhds.mp h 2
    have l:=sym (ca z hz)
    have m:=sym (cb z hz)
    apply tendsto_pi_nhds.mpr;intro i
    fin_cases i <;> exact ((l _).mul (m _)).sub ((l _).mul (m _))
  have dl (z) (hz : z∈ball p R) : Tendsto (fun n=>discr (N n z)) atTop (𝓝 (discr H)):=
    ((tendsto_pi_nhds.mp (lim z hz) 0).mul (tendsto_pi_nhds.mp (lim z hz) 2)).sub ((tendsto_pi_nhds.mp (lim z hz) 1).pow 2)
  have normlim (z) (hz : z∈ball p R) : Tendsto (fun n=>dot (N n z) (N n z)) atTop (𝓝 (dot H H)):=
    tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp (lim z hz) i).mul (tendsto_pi_nhds.mp (lim z hz) i)
  have ds : 0 < |dot H H| :=abs_pos.mpr (fun e=>nn (dotProduct_self_eq_zero.mp e))
  have q:=uniform_margin_on_ball (Ericksen.Phase.dot_jets isOpen_ball nc) ds normlim (fun _ _=>le_rfl)
  have r:=uniform_margin_on_ball (discr_jets isOpen_ball nc) (abs_pos.mpr nd)
    dl (fun _ _=>le_rfl)
  refine ⟨_,_,half_pos ds,half_pos (abs_pos.mpr nd),?_⟩
  filter_upwards [q,r] with n hn hm z hz using ⟨hn z hz,hm z hz⟩

end
end Ericksen.Plane.Dilation
