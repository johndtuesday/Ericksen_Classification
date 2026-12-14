import Ericksen.PhysicalProjectiveOrbit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility KillingFlow
open scoped ContDiff

/-- Both the full real image germ and a smooth marked section give the
same graph over the two readings; every nearby parameter is realized. -/
theorem orbit_box_image_graph {F : V → Vec 17} {a : V} {t : Generator 0} (c : StateOrbitBox F t a) (reg : ContinuousAt F a) :
    (∀ᶠ z in 𝓝 a,F z=F (c.sectionMap (c.reading (F z)))) ∧
    ∀ᶠ u in 𝓝 (c.reading (F a)),c.reading (F (c.sectionMap u))=u := by
  have back := c.read_back
  have lim : Tendsto (fun z => (c.reading (F z),c.clock z)) (𝓝 a) (𝓝 (c.reading (F a),0)) := by
    have h := (c.reading.continuous.continuousAt.comp reg).prodMk c.clock_smooth.continuousAt
    simpa only [c.clock_at] using h.tendsto
  constructor
  · filter_upwards [lim.eventually back,c.recover] with z h r
    exact (congrArg F r).symm.trans h.2.2
  · have lim : Tendsto (fun u : P => (u,(0:ℝ))) (𝓝 (c.reading (F a))) (𝓝 (c.reading (F a),0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    exact (lim.eventually back).mono fun u h => by simpa only [act_zero] using h.1

/-- Equality of the normalized physical states at nearby points is
equivalent to lying on the same local orbit, with the time difference
read from the inverse chart. Both points vary in a common neighborhood. -/
theorem orbit_box_fibers {F : V → Vec 17} {a : V} {t : Generator 0} (c : StateOrbitBox F t a)
    (invar : ∀ᶠ q : V × ℝ in 𝓝 (a,0),F (act t q.2 q.1)=F q.1) :
    ∀ᶠ p : V × V in 𝓝 (a,a), F p.1=F p.2 ↔ p.2=act t (c.clock p.2-c.clock p.1) p.1 := by
  have dt : ContinuousAt (fun p : V × V => c.clock p.2-c.clock p.1) (a,a) :=
    (c.clock_smooth.continuousAt.comp continuousAt_snd).sub (c.clock_smooth.continuousAt.comp continuousAt_fst)
  have lim : Tendsto (fun p : V × V => (p.1,c.clock p.2-c.clock p.1)) (𝓝 (a,a)) (𝓝 (a,0)) := by
    simpa only [sub_self] using (continuousAt_fst.prodMk dt).tendsto
  filter_upwards [(continuous_fst.continuousAt (x:=(a,a))).tendsto.eventually c.recover,
    (continuous_snd.continuousAt (x:=(a,a))).tendsto.eventually c.recover,lim.eventually invar] with p h₁ h₂ h
  constructor
  · intro eq
    calc p.2 = act t (c.clock p.2) (c.sectionMap (c.reading (F p.1))) := eq.symm ▸ h₂.symm
         _ = act t (c.clock p.2-c.clock p.1) (act t (c.clock p.1) (c.sectionMap (c.reading (F p.1)))) := by
              rw [←act_add,sub_add_cancel]
         _ = _ := congrArg _ h₁
  · intro eq; exact h.symm.trans (congrArg F eq.symm)

end
end Ericksen.Plane
