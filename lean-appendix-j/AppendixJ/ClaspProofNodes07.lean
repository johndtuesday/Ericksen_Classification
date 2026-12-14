import AppendixJ.ClaspProofNodes06

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw361 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.add (.mul (.x 1) jet334) (.mul jet170 jet9)) (.add (.mul jet1 jet319) (.mul jet9 jet170))) (.add (.add (.mul (.x 5) jet338) (.mul jet155 jet8)) (.add (.mul jet19 jet330) (.mul jet8 jet155))))) (.scale w40 (.add (.add (.add (.mul (.x 2) jet342) (.mul jet179 jet10)) (.add (.mul jet4 jet226) (.mul jet10 jet179))) (.add (.add (.mul (.x 2) jet342) (.mul jet179 jet10)) (.add (.mul jet4 jet226) (.mul jet10 jet179)))))) (.scale w41 (.add (.add (.add (.mul (.x 2) jet343) (.mul jet154 jet10)) (.add (.mul jet28 jet226) (.mul jet10 jet154))) (.add (.add (.mul (.x 4) jet342) (.mul jet179 jet11)) (.add (.mul jet4 jet147) (.mul jet11 jet179)))))) (.scale w42 (.add (.add (.add (.mul (.x 4) jet343) (.mul jet154 jet11)) (.add (.mul jet28 jet147) (.mul jet11 jet154))) (.add (.add (.mul (.x 4) jet343) (.mul jet154 jet11)) (.add (.mul jet28 jet147) (.mul jet11 jet154)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet344) (.mul jet156 jet11)) (.add (.mul jet5 jet147) (.mul jet11 jet156))) (.add (.add (.mul (.x 6) jet343) (.mul jet154 jet12)) (.add (.mul jet28 jet318) (.mul jet12 jet154)))))) (.scale w43 (.add (.add (.add (.mul (.x 6) jet344) (.mul jet156 jet12)) (.add (.mul jet5 jet318) (.mul jet12 jet156))) (.add (.add (.mul (.x 6) jet344) (.mul jet156 jet12)) (.add (.mul jet5 jet318) (.mul jet12 jet156)))))) (.scale w2 (.add (.add (.add (.mul (.x 7) jet353) (.mul jet184 jet21)) (.add (.mul jet3 jet193) (.mul jet21 jet184))) (.add (.add (.mul (.x 7) jet353) (.mul jet184 jet21)) (.add (.mul jet3 jet193) (.mul jet21 jet184)))))) (.scale negOne (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet354) (.mul jet186 jet20)) (.add (.mul jet35 jet151) (.mul jet20 jet186))) (.add (.add (.mul (.x 7) jet355) (.mul jet188 jet21)) (.add (.mul jet23 jet193) (.mul jet21 jet188))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet356) (.mul jet108 jet9)) (.add (.mul jet40 jet319) (.mul jet9 jet108))) (.add (.add (.mul (.x 6) jet357) (.mul jet102 jet12)) (.add (.mul jet38 jet318) (.mul jet12 jet102)))))) (.scale w0 (.add (.add (.add (.mul (.x 7) jet358) (.mul jet110 jet21)) (.add (.mul jet14 jet193) (.mul jet21 jet110))) (.add (.add (.mul (.x 8) jet354) (.mul jet186 jet13)) (.add (.mul jet35 jet111) (.mul jet13 jet186)))))))) (.scale negOne jet360)))
def raw362 : Step := (.save (.add (.add (.add (.mul (.x 3) jet330) (.mul jet8 jet22)) (.add (.mul (.x 4) jet170) (.mul jet1 jet11))) (.add (.mul (.x 5) jet98) (.mul jet39 jet8))))
def raw363 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet110) (.mul jet14 jet20)) (.add (.mul (.x 8) jet188) (.mul jet23 jet13)))) (.scale w13 (.add (.add (.mul (.x 2) jet103) (.mul jet44 jet10)) (.add (.mul (.x 2) jet103) (.mul jet44 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet107) (.mul jet29 jet10)) (.add (.mul (.x 4) jet103) (.mul jet44 jet11))))) (.scale w14 (.add (.add (.mul (.x 2) jet108) (.mul jet40 jet10)) (.add (.mul (.x 6) jet103) (.mul jet44 jet12))))) (.scale w15 (.add (.add (.mul (.x 4) jet107) (.mul jet29 jet11)) (.add (.mul (.x 4) jet107) (.mul jet29 jet11))))) (.scale w1 (.add (.add (.mul (.x 5) jet98) (.mul jet39 jet8)) (.add (.mul (.x 5) jet98) (.mul jet39 jet8))))) (.scale w16 (.add (.add (.mul (.x 6) jet108) (.mul jet40 jet12)) (.add (.mul (.x 6) jet108) (.mul jet40 jet12))))))) (.scale negOne raw362)))
def raw364 : Step := (.save (.scale w47 raw363))
def data364 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef126),(4160,coef510),(262145,w38),(266240,coef670),(16777280,coef3019),
     (17039360,coef306),(1073741888,coef1581),(1074003968,coef398),(68719476800,coef3111)])]
def raw365 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w1 (.add (.add (.mul (.x 1) jet225) (.mul jet22 jet9)) (.add (.mul (.x 3) jet319) (.mul jet9 jet22))))) (.scale w0 (.add (.add (.mul (.x 3) jet330) (.mul jet8 jet22)) (.add (.mul (.x 5) jet225) (.mul jet22 jet8))))) (.add (.scale w1 jet341) (.scale w1 raw364))))
def data365 : Step.Table :=
  [(0,[]),
   (1,[(1,coef306),(4096,w0),(16777216,coef3112),(1073741824,coef306)]),
   (2,[(65,coef3113),(4160,coef3114),(262145,coef397),(266240,coef3115),(16777280,coef3116),
     (17039360,coef3117),(1073741888,coef3118),(1074003968,coef3119),(68719476800,coef3120)])]
def raw366 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet225) (.mul jet22 jet20)) (.add (.mul (.x 3) jet151) (.mul jet20 jet22)))) (.scale w10 (.add (.add (.mul (.x 1) jet318) (.mul jet12 jet9)) (.add (.mul (.x 6) jet319) (.mul jet9 jet12))))) (.scale w0 (.add (.add (.mul (.x 2) jet330) (.mul jet8 jet10)) (.add (.mul (.x 5) jet226) (.mul jet10 jet8))))) (.scale w10 (.add (.add (.mul (.x 3) jet111) (.mul jet13 jet22)) (.add (.mul (.x 8) jet225) (.mul jet22 jet13))))) (.scale w45 jet351)))
def data366 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3121),(16777216,coef3121)]),
   (2,[(4160,coef3122),(266240,coef3123),(16777280,coef3124),(17039360,coef3123),(1074003968,coef3125),
     (68719476800,coef1292)])]
def raw367 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet111) (.mul jet13 jet20)) (.add (.mul (.x 8) jet151) (.mul jet20 jet13)))) (.scale w34 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w35 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w2 (.add (.add (.mul (.x 3) jet225) (.mul jet22 jet22)) (.add (.mul (.x 3) jet225) (.mul jet22 jet22))))) (.scale w36 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w37 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.zero)))
def data367 : Step.Table :=
  [(0,[]),
   (1,[(64,coef454)])]
def raw368 : Step := (.save (.add (.zero) (.scale w1 raw364)))
def data368 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef126),(4160,coef510),(262145,w38),(266240,coef670),(16777280,coef3019),
     (17039360,coef306),(1073741888,coef1581),(1074003968,coef398),(68719476800,coef3111)])]
def raw369 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet225) (.mul jet22 jet10)) (.add (.mul (.x 3) jet226) (.mul jet10 jet22)))) (.scale w24 (.add (.add (.mul (.x 2) jet193) (.mul jet21 jet10)) (.add (.mul (.x 7) jet226) (.mul jet10 jet21))))) (.zero)))
def data369 : Step.Table :=
  [(0,[]),
   (1,[])]
def raw370 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw366) (.mul jet226 jet22)) (.add (.mul jet10 jet225) (.mul jet22 jet226))) (.add (.add (.mul (.x 4) jet342) (.mul jet179 jet11)) (.add (.mul jet4 jet147) (.mul jet11 jet179)))) (.add (.add (.mul (.x 5) raw369) (.mul jet103 jet8)) (.add (.mul jet44 jet330) (.mul jet8 jet103)))))
def raw371 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 2) raw365) (.mul jet225 jet10)) (.add (.mul jet22 jet226) (.mul jet10 jet225))) (.add (.add (.mul (.x 3) raw366) (.mul jet226 jet22)) (.add (.mul jet10 jet225) (.mul jet22 jet226))))) (.scale w24 (.add (.add (.add (.mul (.x 2) jet359) (.mul jet193 jet10)) (.add (.mul jet21 jet226) (.mul jet10 jet193))) (.add (.add (.mul (.x 7) raw366) (.mul jet226 jet21)) (.add (.mul jet10 jet193) (.mul jet21 jet226)))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) raw367) (.mul jet227 jet20)) (.add (.mul jet41 jet151) (.mul jet20 jet227))) (.add (.add (.mul (.x 3) jet355) (.mul jet188 jet22)) (.add (.mul jet23 jet225) (.mul jet22 jet188))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet356) (.mul jet108 jet9)) (.add (.mul jet40 jet319) (.mul jet9 jet108))) (.add (.add (.mul (.x 6) jet357) (.mul jet102 jet12)) (.add (.mul jet38 jet318) (.mul jet12 jet102)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) raw368) (.mul jet98 jet10)) (.add (.mul jet39 jet226) (.mul jet10 jet98))) (.add (.add (.mul (.x 5) raw369) (.mul jet103 jet8)) (.add (.mul jet44 jet330) (.mul jet8 jet103)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet358) (.mul jet110 jet22)) (.add (.mul jet14 jet225) (.mul jet22 jet110))) (.add (.add (.mul (.x 8) raw367) (.mul jet227 jet13)) (.add (.mul jet41 jet111) (.mul jet13 jet227)))))))) (.scale negOne raw370)))
def raw372 : Step := (.save (.scale w47 jet114))
def data372 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef934),(4160,coef3126),(262145,coef217),(266240,coef163),(16777280,coef3127),
     (1073741888,coef3128),(68719476800,coef775)])]
def raw373 : Step := (.save (.add (.scale w56 jet229) (.scale w1 jet222)))
def raw374 : Step := (.save (.add (.add (.add (.mul (.x 3) jet352) (.mul jet109 jet22)) (.add (.mul (.x 4) raw372) (.mul jet66 jet11))) (.add (.mul (.x 5) raw373) (.mul jet120 jet8))))
def raw375 : Step := (.save (.add (.add (.add (.mul (.x 3) jet225) (.mul jet22 jet22)) (.add (.mul (.x 4) jet152) (.mul jet6 jet11))) (.add (.mul (.x 5) jet227) (.mul jet41 jet8))))
def raw376 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet111) (.mul jet13 jet20)) (.add (.mul (.x 8) jet151) (.mul jet20 jet13)))) (.scale w34 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w35 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w2 (.add (.add (.mul (.x 3) jet225) (.mul jet22 jet22)) (.add (.mul (.x 3) jet225) (.mul jet22 jet22))))) (.scale w36 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w37 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet107) (.mul jet29 jet20)) (.add (.mul (.x 4) jet188) (.mul jet23 jet11)))) (.scale w1 (.add (.add (.mul (.x 1) jet227) (.mul jet41 jet9)) (.add (.mul (.x 3) jet102) (.mul jet38 jet22))))) (.scale w0 (.add (.add (.mul (.x 3) jet98) (.mul jet39 jet22)) (.add (.mul (.x 5) jet227) (.mul jet41 jet8))))))) (.scale negOne raw375)))
def raw377 : Step := (.save (.add (.add (.add (.mul (.x 3) jet193) (.mul jet21 jet22)) (.add (.mul (.x 4) jet184) (.mul jet3 jet11))) (.add (.mul (.x 5) jet186) (.mul jet35 jet8))))
def raw378 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet330) (.mul jet8 jet9)) (.add (.mul (.x 5) jet319) (.mul jet9 jet8)))) (.scale w40 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w41 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w42 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w43 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.scale w2 (.add (.add (.mul (.x 7) jet193) (.mul jet21 jet21)) (.add (.mul (.x 7) jet193) (.mul jet21 jet21))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet107) (.mul jet29 jet20)) (.add (.mul (.x 4) jet188) (.mul jet23 jet11)))) (.scale w2 (.add (.add (.mul (.x 1) jet227) (.mul jet41 jet9)) (.add (.mul (.x 3) jet102) (.mul jet38 jet22))))) (.scale w1 (.add (.add (.mul (.x 4) jet110) (.mul jet14 jet11)) (.add (.mul (.x 8) jet107) (.mul jet29 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) jet186) (.mul jet35 jet8)) (.add (.mul (.x 7) jet98) (.mul jet39 jet21))))))) (.scale negOne raw377)))
def data378 : Step.Table :=
  [(0,[]),
   (1,[(64,coef3129)])]
def raw379 : Step := (.save (.add (.scale w1 raw376) (.scale w1 raw378)))
def data379 : Step.Table :=
  [(0,[]),
   (1,[])]
def raw380 : Step := (.save (.add (.zero) (.scale w1 raw379)))
def raw381 : Step := (.save (.scale w56 jet229))
def raw382 : Step := (.save (.add (.zero) (.scale w1 raw381)))
def raw383 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet98) (.mul jet39 jet9)) (.add (.mul (.x 5) jet102) (.mul jet38 jet8)))) (.scale w40 (.add (.add (.mul (.x 2) jet103) (.mul jet44 jet10)) (.add (.mul (.x 2) jet103) (.mul jet44 jet10))))) (.scale w41 (.add (.add (.mul (.x 2) jet107) (.mul jet29 jet10)) (.add (.mul (.x 4) jet103) (.mul jet44 jet11))))) (.scale w42 (.add (.add (.mul (.x 4) jet107) (.mul jet29 jet11)) (.add (.mul (.x 4) jet107) (.mul jet29 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet108) (.mul jet40 jet11)) (.add (.mul (.x 6) jet107) (.mul jet29 jet12))))) (.scale w43 (.add (.add (.mul (.x 6) jet108) (.mul jet40 jet12)) (.add (.mul (.x 6) jet108) (.mul jet40 jet12))))) (.scale w2 (.add (.add (.mul (.x 7) jet186) (.mul jet35 jet21)) (.add (.mul (.x 7) jet186) (.mul jet35 jet21))))) (.zero)))
def raw384 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet227) (.mul jet41 jet10)) (.add (.mul (.x 3) jet103) (.mul jet44 jet22)))) (.scale w24 (.add (.add (.mul (.x 2) jet186) (.mul jet35 jet10)) (.add (.mul (.x 7) jet103) (.mul jet44 jet21))))) (.zero)))
def raw385 : Step := (.save (.add (.zero) (.scale w1 (.wrap jet350))))
def raw386 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet110) (.mul jet14 jet20)) (.add (.mul (.x 8) jet188) (.mul jet23 jet13)))) (.scale w34 (.add (.add (.mul (.x 2) jet103) (.mul jet44 jet10)) (.add (.mul (.x 2) jet103) (.mul jet44 jet10))))) (.scale w35 (.add (.add (.mul (.x 2) jet108) (.mul jet40 jet10)) (.add (.mul (.x 6) jet103) (.mul jet44 jet12))))) (.scale w2 (.add (.add (.mul (.x 3) jet227) (.mul jet41 jet22)) (.add (.mul (.x 3) jet227) (.mul jet41 jet22))))) (.scale w36 (.add (.add (.mul (.x 4) jet107) (.mul jet29 jet11)) (.add (.mul (.x 4) jet107) (.mul jet29 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) jet108) (.mul jet40 jet11)) (.add (.mul (.x 6) jet107) (.mul jet29 jet12))))) (.scale w37 (.add (.add (.mul (.x 6) jet108) (.mul jet40 jet12)) (.add (.mul (.x 6) jet108) (.mul jet40 jet12))))) (.zero)))
def raw387 : Step := (.save (.add (.zero) (.scale w1 raw373)))
def raw388 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet98) (.mul jet39 jet20)) (.add (.mul (.x 5) jet188) (.mul jet23 jet8)))) (.scale w1 (.add (.add (.mul (.x 2) jet186) (.mul jet35 jet10)) (.add (.mul (.x 7) jet103) (.mul jet44 jet21))))) (.scale w3 (.add (.add (.mul (.x 3) jet108) (.mul jet40 jet22)) (.add (.mul (.x 6) jet227) (.mul jet41 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet110) (.mul jet14 jet8)) (.add (.mul (.x 8) jet98) (.mul jet39 jet13))))) (.scale w44 (.wrap jet350))))
def raw389 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet98) (.mul jet39 jet9)) (.add (.mul (.x 5) jet102) (.mul jet38 jet8)))) (.scale w28 (.add (.add (.mul (.x 2) jet103) (.mul jet44 jet10)) (.add (.mul (.x 2) jet103) (.mul jet44 jet10))))) (.scale w29 (.add (.add (.mul (.x 2) jet107) (.mul jet29 jet10)) (.add (.mul (.x 4) jet103) (.mul jet44 jet11))))) (.scale w30 (.add (.add (.mul (.x 2) jet108) (.mul jet40 jet10)) (.add (.mul (.x 6) jet103) (.mul jet44 jet12))))) (.scale w31 (.add (.add (.mul (.x 4) jet107) (.mul jet29 jet11)) (.add (.mul (.x 4) jet107) (.mul jet29 jet11))))) (.scale w32 (.add (.add (.mul (.x 6) jet108) (.mul jet40 jet12)) (.add (.mul (.x 6) jet108) (.mul jet40 jet12))))) (.scale w1 (.add (.add (.mul (.x 8) jet110) (.mul jet14 jet13)) (.add (.mul (.x 8) jet110) (.mul jet14 jet13))))) (.zero)))
def raw390 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw388) (.mul jet138 jet22)) (.add (.mul jet13 jet227) (.mul jet41 jet111))) (.add (.add (.mul (.x 4) raw389) (.mul jet140 jet11)) (.add (.mul jet7 jet107) (.mul jet29 jet112)))) (.add (.add (.mul (.x 5) raw387) (.mul jet136 jet8)) (.add (.mul jet14 jet98) (.mul jet39 jet110)))))
def raw391 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) raw380) (.mul jet79 jet20)) (.add (.mul jet39 jet188) (.mul jet23 jet98))) (.add (.add (.mul (.x 5) raw382) (.mul jet90 jet8)) (.add (.mul jet23 jet98) (.mul jet39 jet188))))) (.scale w1 (.add (.add (.add (.mul (.x 2) raw383) (.mul jet92 jet10)) (.add (.mul jet35 jet103) (.mul jet44 jet186))) (.add (.add (.mul (.x 7) raw384) (.mul jet94 jet21)) (.add (.mul jet44 jet186) (.mul jet35 jet103)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw385) (.mul jet125 jet22)) (.add (.mul jet40 jet227) (.mul jet41 jet108))) (.add (.add (.mul (.x 6) raw386) (.mul jet127 jet12)) (.add (.mul jet41 jet108) (.mul jet40 jet227)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw387) (.mul jet136 jet8)) (.add (.mul jet14 jet98) (.mul jet39 jet110))) (.add (.add (.mul (.x 8) raw380) (.mul jet79 jet13)) (.add (.mul jet39 jet110) (.mul jet14 jet98)))))))) (.scale negOne raw390)))
def raw392 : Step := (.wrap (.add (.add (.add (.scale w59 (.wrap raw361)) (.scale w61 (.wrap raw371))) (.scale w58 raw374)) (.scale w59 (.wrap raw391))))
def data392 : Step.Table :=
  [(3,[(66,coef3130),(192,coef3131),(4161,coef3132),(8256,coef3133),(262146,coef3134),
     (262272,coef3135),(266241,coef3136),(270336,coef3137),(524352,coef3138),(786432,coef3139),
     (16777281,coef3140),(16781376,coef3141),(17039361,coef3142),(17043456,coef3143),(33554496,coef3144),
     (33816576,coef3145),(1073741889,coef3146),(1073745984,coef3147),(1074003969,coef3148),(1074008064,coef3149),
     (1090519104,coef3150),(1090781184,coef3151),(2147483712,coef3152),(2147745792,coef3153),(68719476801,coef3154),
     (68719480896,coef3155),(68719738881,coef3156),(68719742976,coef3157),(68736254016,coef3158),(68736516096,coef3159),
     (69793218624,coef3160),(69793480704,coef3161),(137438953536,coef3162)])]

theorem batch07 :
    (((raw364.verify data364 &&
    raw365.verify data365) &&
    (raw366.verify data366 &&
    (raw367.verify data367 &&
    raw368.verify data368))) &&
    ((raw369.verify data369 &&
    raw372.verify data372) &&
    (raw378.verify data378 &&
    (raw379.verify data379 &&
    raw392.verify data392)))) = true := by
  decide +kernel

def jet364 : Step := raw364.supply data364 (Step.lhs (Step.lhs (Step.lhs batch07)))
def jet365 : Step := raw365.supply data365 (Step.rhs (Step.lhs (Step.lhs batch07)))
def jet366 : Step := raw366.supply data366 (Step.lhs (Step.rhs (Step.lhs batch07)))
def jet367 : Step := raw367.supply data367 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch07))))
def jet368 : Step := raw368.supply data368 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch07))))
def jet369 : Step := raw369.supply data369 (Step.lhs (Step.lhs (Step.rhs batch07)))
def jet372 : Step := raw372.supply data372 (Step.rhs (Step.lhs (Step.rhs batch07)))
def jet378 : Step := raw378.supply data378 (Step.lhs (Step.rhs (Step.rhs batch07)))
def jet379 : Step := raw379.supply data379 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch07))))
def jet392 : Step := raw392.supply data392 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch07))))

end
end Ericksen.AppendixJ.Contact
