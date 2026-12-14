import AppendixJ.ClaspProofNodes20

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw663 : Step := (.save (.add (.add (.scale w47 jet639) (.scale w1 jet647)) (.scale w44 jet612)))
def data663 : Step.Table :=
  [(0,[]),
   (1,[(1,coef5125),(4096,coef5126),(16777216,coef5127),(1073741824,coef5128)]),
   (2,[(65,coef1041),(4160,coef5129),(262145,coef3861),(266240,coef5130),(16777280,coef5131),
     (17039360,coef5132),(1073741888,coef138),(1074003968,coef5133),(68719476800,coef5134)])]
def raw664 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet591) (.mul jet51 jet2)) (.add (.mul jet22 jet143) (.mul jet2 jet51))) (.add (.add (.mul (.x 3) jet587) (.mul jet27 jet6)) (.add (.mul jet20 jet58) (.mul jet6 jet27))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet588) (.mul jet34 jet19)) (.add (.mul jet12 jet129) (.mul jet19 jet34))) (.add (.add (.mul (.x 6) jet589) (.mul jet62 jet5)) (.add (.mul jet9 jet131) (.mul jet5 jet62)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet577) (.mul jet61 jet4)) (.add (.mul jet8 jet82) (.mul jet4 jet61))) (.add (.add (.mul (.x 5) jet614) (.mul jet33 jet1)) (.add (.mul jet10 jet128) (.mul jet1 jet33)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet590) (.mul jet18 jet6)) (.add (.mul jet13 jet58) (.mul jet6 jet18))) (.add (.add (.mul (.x 8) jet591) (.mul jet51 jet7)) (.add (.mul jet22 jet115) (.mul jet7 jet51)))))) (.scale w45 raw663)))
def raw665 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 4) jet587) (.mul jet27 jet28)) (.add (.mul jet20 jet130) (.mul jet28 jet27))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet591) (.mul jet51 jet19)) (.add (.mul jet22 jet129) (.mul jet19 jet51))) (.add (.add (.mul (.x 3) jet589) (.mul jet62 jet6)) (.add (.mul jet9 jet58) (.mul jet6 jet62)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) jet590) (.mul jet18 jet28)) (.add (.mul jet13 jet130) (.mul jet28 jet18))) (.add (.add (.mul (.x 8) jet615) (.mul jet52 jet7)) (.add (.mul jet11 jet115) (.mul jet7 jet52)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet583) (.mul jet63 jet1)) (.add (.mul jet21 jet128) (.mul jet1 jet63))) (.add (.add (.mul (.x 7) jet577) (.mul jet61 jet3)) (.add (.mul jet8 jet69) (.mul jet3 jet61)))))) (.scale w47 jet661)))
def data665 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1549),(4096,coef5135),(16777216,coef2412),(1073741824,coef1549)]),
   (2,[(65,coef5136),(4160,coef5137),(262145,w47),(266240,coef5138),(16777280,coef5139),
     (17039360,coef5140),(1073741888,coef5141),(1074003968,coef5142),(68719476800,coef5143)])]
def raw666 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.mul (.x 0) jet590) (.mul jet18 jet2)) (.add (.mul jet13 jet143) (.mul jet2 jet18))) (.add (.add (.mul (.x 8) jet587) (.mul jet27 jet7)) (.add (.mul jet20 jet115) (.mul jet7 jet27))))) (.scale w34 (.add (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33))) (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33)))))) (.scale w35 (.add (.add (.add (.mul (.x 2) jet588) (.mul jet34 jet4)) (.add (.mul jet12 jet82) (.mul jet4 jet34))) (.add (.add (.mul (.x 6) jet614) (.mul jet33 jet5)) (.add (.mul jet10 jet131) (.mul jet5 jet33)))))) (.scale w2 (.add (.add (.add (.mul (.x 3) jet591) (.mul jet51 jet6)) (.add (.mul jet22 jet58) (.mul jet6 jet51))) (.add (.add (.mul (.x 3) jet591) (.mul jet51 jet6)) (.add (.mul jet22 jet58) (.mul jet6 jet51)))))) (.scale w36 (.add (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52))) (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet588) (.mul jet34 jet28)) (.add (.mul jet12 jet130) (.mul jet28 jet34))) (.add (.add (.mul (.x 6) jet615) (.mul jet52 jet5)) (.add (.mul jet11 jet131) (.mul jet5 jet52)))))) (.scale w37 (.add (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34))) (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34)))))) (.zero)))
def raw667 : Step := (.save (.add (.zero) (.scale w1 raw663)))
def data667 : Step.Table :=
  [(0,[]),
   (1,[(1,coef5125),(4096,coef5126),(16777216,coef5127),(1073741824,coef5128)]),
   (2,[(65,coef1041),(4160,coef5129),(262145,coef3861),(266240,coef5130),(16777280,coef5131),
     (17039360,coef5132),(1073741888,coef138),(1074003968,coef5133),(68719476800,coef5134)])]
def raw668 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet577) (.mul jet61 jet2)) (.add (.mul jet8 jet143) (.mul jet2 jet61))) (.add (.add (.mul (.x 1) jet578) (.mul jet128 jet19)) (.add (.mul jet1 jet129) (.mul jet19 jet128)))) (.add (.add (.mul (.x 2) jet576) (.mul jet57 jet4)) (.add (.mul jet39 jet82) (.mul jet4 jet57)))))
def raw669 : Step := (.save (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 1) jet590) (.mul jet18 jet19)) (.add (.mul jet13 jet129) (.mul jet19 jet18))) (.add (.add (.mul (.x 8) jet589) (.mul jet62 jet7)) (.add (.mul jet9 jet115) (.mul jet7 jet62))))) (.scale w2 (.add (.add (.add (.mul (.x 2) jet591) (.mul jet51 jet4)) (.add (.mul jet22 jet82) (.mul jet4 jet51))) (.add (.add (.mul (.x 3) jet614) (.mul jet33 jet6)) (.add (.mul jet10 jet58) (.mul jet6 jet33)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet588) (.mul jet34 jet6)) (.add (.mul jet12 jet58) (.mul jet6 jet34))) (.add (.add (.mul (.x 6) jet591) (.mul jet51 jet5)) (.add (.mul jet22 jet131) (.mul jet5 jet51)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet590) (.mul jet18 jet1)) (.add (.mul jet13 jet128) (.mul jet1 jet18))) (.add (.add (.mul (.x 8) jet577) (.mul jet61 jet7)) (.add (.mul jet8 jet115) (.mul jet7 jet61)))))) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.add (.mul (.x 0) jet599) (.mul jet115 jet2)) (.add (.mul jet7 jet143) (.mul jet2 jet115))) (.add (.add (.mul (.x 8) jet593) (.mul jet143 jet7)) (.add (.mul jet2 jet115) (.mul jet7 jet143))))) (.scale w13 (.add (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82))) (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet592) (.mul jet130 jet4)) (.add (.mul jet28 jet82) (.mul jet4 jet130))) (.add (.add (.mul (.x 4) jet623) (.mul jet82 jet28)) (.add (.mul jet4 jet130) (.mul jet28 jet82)))))) (.scale w14 (.add (.add (.add (.mul (.x 2) jet624) (.mul jet131 jet4)) (.add (.mul jet5 jet82) (.mul jet4 jet131))) (.add (.add (.mul (.x 6) jet623) (.mul jet82 jet5)) (.add (.mul jet4 jet131) (.mul jet5 jet82)))))) (.scale w15 (.add (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130))) (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet578) (.mul jet128 jet1)) (.add (.mul jet1 jet128) (.mul jet1 jet128))) (.add (.add (.mul (.x 5) jet578) (.mul jet128 jet1)) (.add (.mul jet1 jet128) (.mul jet1 jet128)))))) (.scale w16 (.add (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131))) (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131)))))))) (.scale negOne raw668)))
def raw670 : Step := (.save (.scale w53 raw669))
def data670 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1463)]),
   (3,[(66,coef5144),(192,coef5145),(4161,coef5146),(8256,coef5147),(262272,coef1170),
     (266241,coef5148),(270336,coef5149),(524352,w0),(16777281,coef5150),(16781376,coef5151),
     (17039361,coef5148),(17043456,coef4977),(33554496,coef5152),(33816576,coef5153),(1073741889,coef5154),
     (1073745984,coef5155),(1074003969,coef5156),(1074008064,coef5157),(1090519104,coef5158),(1090781184,coef5159),
     (2147483712,coef5160),(2147745792,coef5161),(68719476801,coef5162),(68719480896,coef5163),(68719738881,coef5164),
     (68719742976,coef4892),(68736254016,coef5165),(68736516096,coef5166),(69793218624,coef5167),(69793480704,coef5168),
     (137438953536,coef5169)])]
def raw671 : Step := (.save (.add (.zero) (.scale w1 raw670)))
def data671 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1463)]),
   (3,[(66,coef5144),(192,coef5145),(4161,coef5146),(8256,coef5147),(262272,coef1170),
     (266241,coef5148),(270336,coef5149),(524352,w0),(16777281,coef5150),(16781376,coef5151),
     (17039361,coef5148),(17043456,coef4977),(33554496,coef5152),(33816576,coef5153),(1073741889,coef5154),
     (1073745984,coef5155),(1074003969,coef5156),(1074008064,coef5157),(1090519104,coef5158),(1090781184,coef5159),
     (2147483712,coef5160),(2147745792,coef5161),(68719476801,coef5162),(68719480896,coef5163),(68719738881,coef5164),
     (68719742976,coef4892),(68736254016,coef5165),(68736516096,coef5166),(69793218624,coef5167),(69793480704,coef5168),
     (137438953536,coef5169)])]
def raw672 : Step := (.save (.add (.zero) (.scale w1 jet661)))
def data672 : Step.Table :=
  [(0,[]),
   (1,[(1,coef460),(4096,coef5110),(16777216,coef1295),(1073741824,coef460)]),
   (2,[(65,coef836),(4160,coef5111),(262145,coef381),(266240,coef5112),(16777280,coef5113),
     (17039360,coef5114),(1073741888,coef549),(1074003968,coef4546),(68719476800,coef5115)])]
def raw673 : Step := (.save (.add (.zero) (.scale w1 jet581)))
def raw674 : Step := (.save (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 2) jet591) (.mul jet51 jet4)) (.add (.mul jet22 jet82) (.mul jet4 jet51))) (.add (.add (.mul (.x 3) jet614) (.mul jet33 jet6)) (.add (.mul jet10 jet58) (.mul jet6 jet33))))) (.scale w24 (.add (.add (.add (.mul (.x 2) jet583) (.mul jet63 jet4)) (.add (.mul jet21 jet82) (.mul jet4 jet63))) (.add (.add (.mul (.x 7) jet614) (.mul jet33 jet3)) (.add (.mul jet10 jet69) (.mul jet3 jet33)))))) (.zero)))
def raw675 : Step := (.save (.add (.scale w47 jet605) (.scale w44 jet612)))
def data675 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef71),(4160,coef5170),(262145,coef981),(266240,coef5171),(16777280,coef5172),
     (17039360,coef1463),(1073741888,coef5173),(1074003968,coef1725),(68719476800,coef729)])]
def raw676 : Step := (.save (.add (.zero) (.scale w1 raw675)))
def data676 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef71),(4160,coef5170),(262145,coef981),(266240,coef5171),(16777280,coef5172),
     (17039360,coef1463),(1073741888,coef5173),(1074003968,coef1725),(68719476800,coef729)])]
def raw677 : Step := (.save (.add (.add (.add (.add (.scale w22 (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 4) jet587) (.mul jet27 jet28)) (.add (.mul jet20 jet130) (.mul jet28 jet27))))) (.scale w22 (.add (.add (.add (.mul (.x 1) jet583) (.mul jet63 jet19)) (.add (.mul jet21 jet129) (.mul jet19 jet63))) (.add (.add (.mul (.x 7) jet589) (.mul jet62 jet3)) (.add (.mul jet9 jet69) (.mul jet3 jet62)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet590) (.mul jet18 jet4)) (.add (.mul jet13 jet82) (.mul jet4 jet18))) (.add (.add (.mul (.x 8) jet614) (.mul jet33 jet7)) (.add (.mul jet10 jet115) (.mul jet7 jet33)))))) (.scale w23 (.add (.add (.add (.mul (.x 5) jet583) (.mul jet63 jet1)) (.add (.mul jet21 jet128) (.mul jet1 jet63))) (.add (.add (.mul (.x 7) jet577) (.mul jet61 jet3)) (.add (.mul jet8 jet69) (.mul jet3 jet61)))))) (.scale w48 jet661)))
def data677 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4969),(16777216,coef4969)]),
   (2,[(65,coef4848),(4160,coef5174),(262145,coef4850),(266240,coef5175),(16777280,coef5176),
     (17039360,coef5177),(1073741888,coef4854),(1074003968,coef5178),(68719476800,coef4973)])]
def raw678 : Step := (.save (.add (.add (.add (.add (.add (.mul (.x 3) raw664) (.mul jet431 jet6)) (.add (.mul jet226 jet58) (.mul jet6 jet431))) (.add (.add (.mul jet10 jet591) (.mul jet51 jet33)) (.add (.mul jet22 jet614) (.mul jet33 jet51)))) (.add (.add (.add (.mul (.x 4) raw677) (.mul jet178 jet28)) (.add (.mul jet179 jet130) (.mul jet28 jet178))) (.add (.add (.mul jet4 jet615) (.mul jet52 jet82)) (.add (.mul jet11 jet623) (.mul jet82 jet52))))) (.add (.add (.add (.mul (.x 5) raw674) (.mul jet434 jet1)) (.add (.mul jet103 jet128) (.mul jet1 jet434))) (.add (.add (.mul jet44 jet577) (.mul jet61 jet81)) (.add (.mul jet8 jet565) (.mul jet81 jet61))))))
def raw679 : Step := (.wrap (.add (.add (.add (.scale w24 (.add (.add (.add (.add (.mul (.x 2) jet662) (.mul jet430 jet4)) (.add (.mul jet225 jet82) (.mul jet4 jet430))) (.add (.add (.mul jet22 jet614) (.mul jet33 jet51)) (.add (.mul jet10 jet591) (.mul jet51 jet33)))) (.add (.add (.add (.mul (.x 3) raw664) (.mul jet431 jet6)) (.add (.mul jet226 jet58) (.mul jet6 jet431))) (.add (.add (.mul jet10 jet591) (.mul jet51 jet33)) (.add (.mul jet22 jet614) (.mul jet33 jet51)))))) (.scale w24 (.add (.add (.add (.add (.mul (.x 2) raw665) (.mul jet192 jet4)) (.add (.mul jet193 jet82) (.mul jet4 jet192))) (.add (.add (.mul jet21 jet614) (.mul jet33 jet63)) (.add (.mul jet10 jet583) (.mul jet63 jet33)))) (.add (.add (.add (.mul (.x 7) raw664) (.mul jet431 jet3)) (.add (.mul jet226 jet69) (.mul jet3 jet431))) (.add (.add (.mul jet10 jet583) (.mul jet63 jet33)) (.add (.mul jet21 jet614) (.mul jet33 jet63))))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.add (.mul (.x 0) raw666) (.mul jet432 jet2)) (.add (.mul jet227 jet143) (.mul jet2 jet432))) (.add (.add (.mul jet41 jet587) (.mul jet27 jet55)) (.add (.mul jet20 jet596) (.mul jet55 jet27)))) (.add (.add (.add (.mul (.x 3) raw667) (.mul jet187 jet6)) (.add (.mul jet188 jet58) (.mul jet6 jet187))) (.add (.add (.mul jet23 jet591) (.mul jet51 jet54)) (.add (.mul jet22 jet564) (.mul jet54 jet51)))))) (.scale w10 (.add (.add (.add (.add (.mul (.x 1) raw671) (.mul jet189 jet19)) (.add (.mul jet108 jet129) (.mul jet19 jet189))) (.add (.add (.mul jet40 jet589) (.mul jet62 jet80)) (.add (.mul jet9 jet570) (.mul jet80 jet62)))) (.add (.add (.add (.mul (.x 6) raw672) (.mul jet190 jet5)) (.add (.mul jet102 jet131) (.mul jet5 jet190))) (.add (.add (.mul jet38 jet588) (.mul jet34 jet56)) (.add (.mul jet12 jet616) (.mul jet56 jet34))))))) (.scale w0 (.add (.add (.add (.add (.mul (.x 2) raw673) (.mul jet433 jet4)) (.add (.mul jet98 jet82) (.mul jet4 jet433))) (.add (.add (.mul jet39 jet614) (.mul jet33 jet57)) (.add (.mul jet10 jet576) (.mul jet57 jet33)))) (.add (.add (.add (.mul (.x 5) raw674) (.mul jet434 jet1)) (.add (.mul jet103 jet128) (.mul jet1 jet434))) (.add (.add (.mul jet44 jet577) (.mul jet61 jet81)) (.add (.mul jet8 jet565) (.mul jet81 jet61))))))) (.scale w10 (.add (.add (.add (.add (.mul (.x 3) raw676) (.mul jet191 jet6)) (.add (.mul jet110 jet58) (.mul jet6 jet191))) (.add (.add (.mul jet14 jet591) (.mul jet51 jet67)) (.add (.mul jet22 jet563) (.mul jet67 jet51)))) (.add (.add (.add (.mul (.x 8) raw666) (.mul jet432 jet7)) (.add (.mul jet227 jet115) (.mul jet7 jet432))) (.add (.add (.mul jet41 jet590) (.mul jet18 jet55)) (.add (.mul jet13 jet596) (.mul jet55 jet18))))))))) (.scale negOne raw678)))
def data679 : Step.Table :=
  [(3,[(66,coef5179),(192,coef5180),(4161,coef5181),(8256,coef5182),(262146,coef5183),
     (262272,coef5184),(266241,coef5185),(270336,coef5186),(524352,coef5187),(786432,coef5188),
     (16777281,coef5189),(16781376,coef5190),(17039361,coef5191),(17043456,coef5192),(33554496,coef5193),
     (33816576,coef5194),(1073741889,coef5195),(1073745984,coef5196),(1074003969,coef5197),(1074008064,coef5198),
     (1090519104,coef5199),(1090781184,coef5200),(2147483712,coef5201),(2147745792,coef5202),(68719476801,coef5203),
     (68719480896,coef5204),(68719738881,coef5205),(68719742976,coef5206),(68736254016,coef5207),(68736516096,coef5208),
     (69793218624,coef5209),(69793480704,coef5210),(137438953536,coef5211),(137439215616,coef5212)])]

theorem batch21 :
    (((raw663.verify data663 &&
    raw665.verify data665) &&
    (raw667.verify data667 &&
    (raw670.verify data670 &&
    raw671.verify data671))) &&
    ((raw672.verify data672 &&
    raw675.verify data675) &&
    (raw676.verify data676 &&
    (raw677.verify data677 &&
    raw679.verify data679)))) = true := by
  decide +kernel

def jet663 : Step := raw663.supply data663 (Step.lhs (Step.lhs (Step.lhs batch21)))
def jet665 : Step := raw665.supply data665 (Step.rhs (Step.lhs (Step.lhs batch21)))
def jet667 : Step := raw667.supply data667 (Step.lhs (Step.rhs (Step.lhs batch21)))
def jet670 : Step := raw670.supply data670 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch21))))
def jet671 : Step := raw671.supply data671 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch21))))
def jet672 : Step := raw672.supply data672 (Step.lhs (Step.lhs (Step.rhs batch21)))
def jet675 : Step := raw675.supply data675 (Step.rhs (Step.lhs (Step.rhs batch21)))
def jet676 : Step := raw676.supply data676 (Step.lhs (Step.rhs (Step.rhs batch21)))
def jet677 : Step := raw677.supply data677 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch21))))
def jet679 : Step := raw679.supply data679 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch21))))

end
end Ericksen.AppendixJ.Contact
