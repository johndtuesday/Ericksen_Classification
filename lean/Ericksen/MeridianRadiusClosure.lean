import Ericksen.MeridianNormBarrier

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

/-- A bounded signed latitude prevents an interior zero of the continued norm at any
accumulation point of its positive interval. Only a local bound on the norm derivative
is required at the accumulation point. -/
theorem latitude_prevents_interior_zero {N Y : ℝ→ℝ} {U : Set ℝ} (conv : Convex ℝ U)
    {κ : ℝ} (k : κ≠0) (pos : ∀ t∈U,0<N t) (reg : ∀ t∈U,DifferentiableAt ℝ N t)
    (vol : ∀ t∈U,HasDerivAt Y (κ/(Real.sqrt (N t))^3) t) (lat : ∀ t∈U,|Y t|≤1)
    {z : ℝ} (cl : z∈closure U) (az : AnalyticAt ℝ N z) : 0<N z := by
  let K:=|deriv N z|+1
  have h : ∀ᶠ t in 𝓝 z, |deriv N t|<K := az.deriv.continuousAt.abs.eventually
    (gt_mem_nhds (show |deriv N z|<K by dsimp [K];linarith))
  obtain ⟨r,hr,small⟩:=Metric.mem_nhds_iff.mp h
  let D:=U ∩ Metric.ball z r
  have cz : z∈closure D := Metric.isOpen_ball.closure_inter ⟨cl,Metric.mem_ball_self hr⟩
  obtain ⟨a,ha⟩:= (Set.Nonempty.of_closure ⟨z,cz⟩ : D.Nonempty)
  have bd:=bounded_latitude_radius (conv.inter (convex_ball z r)) k
    (fun t ht=>pos t ht.1) (fun t ht=>reg t ht.1) (fun _ ht=>(small ht.2).le)
    (fun t ht=>vol t ht.1) (fun t ht=>lat t ht.1) ha
  let C:=(Real.sqrt (N a))⁻¹+2*|K/κ|
  have q : (1:ℝ)≤Real.sqrt (N z)*C := ContinuousWithinAt.closure_le cz continuousWithinAt_const
    ((Real.continuous_sqrt.continuousAt.comp az.continuousAt).mul continuousAt_const).continuousWithinAt (by
      intro t ht
      have pr:=Real.sqrt_pos.mpr (pos t ht.1)
      have b:=mul_le_mul_of_nonneg_left (bd t ht) pr.le
      simpa [pr.ne',C] using b)
  by_contra! bad
  rw [Real.sqrt_eq_zero_of_nonpos bad,zero_mul] at q
  linarith

/-- A bounded signed latitude on the marked positive component of an analytic norm
keeps that component positive throughout the connected forward interval. -/
theorem bounded_latitude_fills_arc {N Y : ℝ→ℝ} {I : Set ℝ} {u κ : ℝ}
    (oi : IsOpen I) (ci : IsPreconnected I) (hu : u∈I) (nu : 0<N u)
    (an : AnalyticOnNhd ℝ N I) (k : κ≠0)
    (vol : ∀ t∈connectedComponentIn (I ∩ N ⁻¹' Ioi 0) u,HasDerivAt Y (κ/(Real.sqrt (N t))^3) t)
    (lat : ∀ t∈connectedComponentIn (I ∩ N ⁻¹' Ioi 0) u,|Y t|≤1) : ∀ t∈I,0<N t := by
  let V:=I ∩ N ⁻¹' Ioi 0
  let U:=connectedComponentIn V u
  have ov : IsOpen V := an.continuousOn.isOpen_inter_preimage oi isOpen_Ioi
  have uu : u∈U:=mem_connectedComponentIn (⟨hu,nu⟩ : u∈V)
  have sub : U⊆V:=connectedComponentIn_subset _ _
  have conn : IsPreconnected U:=isPreconnected_connectedComponentIn
  have all : I⊆U := by
    apply ci.subset_of_closure_inter_subset ov.connectedComponentIn ⟨u,hu,uu⟩
    let K:=closure U ∩ I
    have sk : U⊆K:=fun _ ht=>⟨subset_closure ht,(sub ht).1⟩
    apply (conn.subset_closure sk inter_subset_left).subset_connectedComponentIn (sk uu)
    intro t ht
    exact ⟨ht.2,latitude_prevents_interior_zero conn.ordConnected.convex k (fun _ h=>(sub h).2)
      (fun s h=>(an s (sub h).1).differentiableAt) vol lat ht.1 (an t ht.2)⟩
  exact fun _ h=>(sub (all h)).2

end
end Ericksen.Variable
