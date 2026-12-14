import AppendixJ.ClaspProofNodes19

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw649 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet592) (.mul jet130 jet2)) (.add (.mul jet28 jet143) (.mul jet2 jet130))) (.add (.add (.mul (.x 4) jet593) (.mul jet143 jet28)) (.add (.mul jet2 jet130) (.mul jet28 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet594) (.mul jet58 jet19)) (.add (.mul jet6 jet129) (.mul jet19 jet58))) (.add (.add (.mul (.x 3) jet595) (.mul jet129 jet6)) (.add (.mul jet19 jet58) (.mul jet6 jet129)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet578) (.mul jet128 jet6)) (.add (.mul jet1 jet58) (.mul jet6 jet128))) (.add (.add (.mul (.x 5) jet594) (.mul jet58 jet1)) (.add (.mul jet6 jet128) (.mul jet1 jet58)))))) (.add (.scale w1 jet648) (.scale w1 jet613))))
def raw650 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet594) (.mul jet58 jet2)) (.add (.mul jet6 jet143) (.mul jet2 jet58))) (.add (.add (.mul (.x 3) jet593) (.mul jet143 jet6)) (.add (.mul jet2 jet58) (.mul jet6 jet143))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet592) (.mul jet130 jet19)) (.add (.mul jet28 jet129) (.mul jet19 jet130))) (.add (.add (.mul (.x 4) jet595) (.mul jet129 jet28)) (.add (.mul jet19 jet130) (.mul jet28 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) jet624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet599) (.mul jet115 jet6)) (.add (.mul jet7 jet58) (.mul jet6 jet115))) (.add (.add (.mul (.x 8) jet594) (.mul jet58 jet7)) (.add (.mul jet6 jet115) (.mul jet7 jet58)))))) (.scale w46 jet635)))
def data650 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4183),(16777216,coef4183)]),
   (2,[(4160,coef4185),(16777280,coef4186),(1074003968,coef3997),(68719476800,coef3029)])]
def raw651 : Step := (.save (.add (.add (.scale w38 (.add (.add (.add (.mul (.x 3) jet624) (.mul jet131 jet6)) (.add (.mul jet5 jet58) (.mul jet6 jet131))) (.add (.add (.mul (.x 6) jet594) (.mul jet58 jet5)) (.add (.mul jet6 jet131) (.mul jet5 jet58))))) (.scale w24 (.add (.add (.add (.mul (.x 4) jet600) (.mul jet69 jet28)) (.add (.mul jet3 jet130) (.mul jet28 jet69))) (.add (.add (.mul (.x 7) jet592) (.mul jet130 jet3)) (.add (.mul jet28 jet69) (.mul jet3 jet130)))))) (.scale w50 jet627)))
def data651 : Step.Table :=
  [(0,[]),
   (1,[(64,coef3935)]),
   (2,[(128,coef5010),(4097,coef174),(8192,coef4183),(16777217,coef174),(16781312,coef5011),
     (33554432,coef5012),(1073741825,coef5013),(1073745920,coef5014),(1090519040,coef4064),(2147483648,coef5015)]),
   (3,[(66,coef5016),(192,coef5017),(4161,coef5018),(8256,coef5019),(262272,coef5020),
     (266241,coef4189),(270336,coef5021),(524352,coef3405),(16777281,coef5022),(16781376,coef5023),
     (17039361,coef5024),(17043456,coef5025),(33554496,coef5026),(33816576,coef5027),(1073741889,coef5028),
     (1073745984,coef5029),(1074003969,coef3741),(1074008064,coef5030),(1090519104,coef5031),(1090781184,coef5032),
     (2147483712,coef5033),(2147745792,coef5034),(68719476801,coef1074),(68719480896,coef5035),(68719738881,coef5036),
     (68719742976,coef5037),(68736254016,coef5038),(68736516096,coef5039),(69793218624,coef5040),(69793480704,coef5041),
     (137438953536,coef5042)])]
def raw652 : Step := (.save (.add (.zero) (.scale w1 jet635)))
def data652 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4957),(4096,coef4958),(16777216,coef4959),(1073741824,coef4960)])]
def raw653 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.mul (.x 0) jet599) (.mul jet115 jet2)) (.add (.mul jet7 jet143) (.mul jet2 jet115))) (.add (.add (.mul (.x 8) jet593) (.mul jet143 jet7)) (.add (.mul jet2 jet115) (.mul jet7 jet143))))) (.scale w34 (.add (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82))) (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82)))))) (.scale w35 (.add (.add (.add (.mul (.x 2) jet624) (.mul jet131 jet4)) (.add (.mul jet5 jet82) (.mul jet4 jet131))) (.add (.add (.mul (.x 6) jet623) (.mul jet82 jet5)) (.add (.mul jet4 jet131) (.mul jet5 jet82)))))) (.scale w2 (.add (.add (.add (.mul (.x 3) jet594) (.mul jet58 jet6)) (.add (.mul jet6 jet58) (.mul jet6 jet58))) (.add (.add (.mul (.x 3) jet594) (.mul jet58 jet6)) (.add (.mul jet6 jet58) (.mul jet6 jet58)))))) (.scale w36 (.add (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130))) (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet624) (.mul jet131 jet28)) (.add (.mul jet5 jet130) (.mul jet28 jet131))) (.add (.add (.mul (.x 6) jet592) (.mul jet130 jet5)) (.add (.mul jet28 jet131) (.mul jet5 jet130)))))) (.scale w37 (.add (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131))) (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131)))))) (.zero)))
def data653 : Step.Table :=
  [(0,[]),
   (1,[(64,coef5043)]),
   (3,[(66,coef5044),(192,coef5045),(4161,coef5046),(8256,coef5047),(262146,coef5048),
     (262272,coef5049),(266241,coef5050),(270336,coef5051),(524352,coef5052),(786432,coef728),
     (16777281,coef5053),(16781376,coef5054),(17039361,coef5055),(17043456,coef5056),(33554496,coef5057),
     (33816576,coef5058),(1073741889,coef5059),(1073745984,coef5060),(1074003969,coef5061),(1074008064,coef5062),
     (1090519104,coef5063),(1090781184,coef5064),(2147483712,coef5065),(2147745792,coef5066),(68719476801,coef5067),
     (68719480896,coef5068),(68719738881,coef5069),(68719742976,coef5070),(68736254016,coef5071),(68736516096,coef5072),
     (69793218624,coef5073),(69793480704,coef5074),(137438953536,coef5075)])]
def raw654 : Step := (.save (.add (.zero) (.scale w1 jet648)))
def data654 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4530),(4096,coef5001),(16777216,coef5002),(1073741824,coef4530)]),
   (2,[(65,coef4993),(4160,coef5003),(262145,coef5004),(266240,coef5005),(16777280,coef5006),
     (17039360,coef5007),(1073741888,coef4999),(1074003968,coef5008),(68719476800,coef5009)])]
def raw655 : Step := (.save (.add (.zero) (.scale w1 jet613)))
def data655 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef4725),(4160,coef4726),(262145,coef3861),(266240,coef4727),(16777280,coef4728),
     (17039360,coef1542),(1073741888,coef4729),(1074003968,coef839),(68719476800,coef729)])]
def raw656 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet600) (.mul jet69 jet2)) (.add (.mul jet3 jet143) (.mul jet2 jet69))) (.add (.add (.mul (.x 7) jet593) (.mul jet143 jet3)) (.add (.mul jet2 jet69) (.mul jet3 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129)))))) (.scale w1 (.add (.add (.add (.mul (.x 3) jet599) (.mul jet115 jet6)) (.add (.mul jet7 jet58) (.mul jet6 jet115))) (.add (.add (.mul (.x 8) jet594) (.mul jet58 jet7)) (.add (.mul jet6 jet115) (.mul jet7 jet58)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet624) (.mul jet131 jet1)) (.add (.mul jet5 jet128) (.mul jet1 jet131))) (.add (.add (.mul (.x 6) jet578) (.mul jet128 jet5)) (.add (.mul jet1 jet131) (.mul jet5 jet128)))))) (.scale w1 jet635)))
def raw657 : Step := (.save (.add (.add (.add (.add (.add (.mul (.x 3) raw649) (.mul jet591 jet6)) (.add (.mul jet51 jet58) (.mul jet6 jet591))) (.add (.add (.mul jet22 jet594) (.mul jet58 jet51)) (.add (.mul jet6 jet591) (.mul jet51 jet58)))) (.add (.add (.add (.mul (.x 4) raw656) (.mul jet594 jet28)) (.add (.mul jet58 jet130) (.mul jet28 jet594))) (.add (.add (.mul jet6 jet592) (.mul jet130 jet58)) (.add (.mul jet28 jet594) (.mul jet58 jet130))))) (.add (.add (.add (.mul (.x 5) raw653) (.mul jet596 jet1)) (.add (.mul jet55 jet128) (.mul jet1 jet596))) (.add (.add (.mul jet41 jet578) (.mul jet128 jet55)) (.add (.mul jet1 jet596) (.mul jet55 jet128))))))
def raw658 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.add (.mul (.x 0) jet628) (.mul jet590 jet2)) (.add (.mul jet18 jet143) (.mul jet2 jet590))) (.add (.add (.mul jet13 jet593) (.mul jet143 jet18)) (.add (.mul jet2 jet590) (.mul jet18 jet143)))) (.add (.add (.add (.mul (.x 8) jet632) (.mul jet587 jet7)) (.add (.mul jet27 jet115) (.mul jet7 jet587))) (.add (.add (.mul jet20 jet599) (.mul jet115 jet27)) (.add (.mul jet7 jet587) (.mul jet27 jet115)))))) (.scale w34 (.add (.add (.add (.add (.mul (.x 2) jet636) (.mul jet614 jet4)) (.add (.mul jet33 jet82) (.mul jet4 jet614))) (.add (.add (.mul jet10 jet623) (.mul jet82 jet33)) (.add (.mul jet4 jet614) (.mul jet33 jet82)))) (.add (.add (.add (.mul (.x 2) jet636) (.mul jet614 jet4)) (.add (.mul jet33 jet82) (.mul jet4 jet614))) (.add (.add (.mul jet10 jet623) (.mul jet82 jet33)) (.add (.mul jet4 jet614) (.mul jet33 jet82))))))) (.scale w35 (.add (.add (.add (.add (.mul (.x 2) jet637) (.mul jet588 jet4)) (.add (.mul jet34 jet82) (.mul jet4 jet588))) (.add (.add (.mul jet12 jet623) (.mul jet82 jet34)) (.add (.mul jet4 jet588) (.mul jet34 jet82)))) (.add (.add (.add (.mul (.x 6) jet636) (.mul jet614 jet5)) (.add (.mul jet33 jet131) (.mul jet5 jet614))) (.add (.add (.mul jet10 jet624) (.mul jet131 jet33)) (.add (.mul jet5 jet614) (.mul jet33 jet131))))))) (.scale w2 (.add (.add (.add (.add (.mul (.x 3) raw649) (.mul jet591 jet6)) (.add (.mul jet51 jet58) (.mul jet6 jet591))) (.add (.add (.mul jet22 jet594) (.mul jet58 jet51)) (.add (.mul jet6 jet591) (.mul jet51 jet58)))) (.add (.add (.add (.mul (.x 3) raw649) (.mul jet591 jet6)) (.add (.mul jet51 jet58) (.mul jet6 jet591))) (.add (.add (.mul jet22 jet594) (.mul jet58 jet51)) (.add (.mul jet6 jet591) (.mul jet51 jet58))))))) (.scale w36 (.add (.add (.add (.add (.mul (.x 4) raw650) (.mul jet615 jet28)) (.add (.mul jet52 jet130) (.mul jet28 jet615))) (.add (.add (.mul jet11 jet592) (.mul jet130 jet52)) (.add (.mul jet28 jet615) (.mul jet52 jet130)))) (.add (.add (.add (.mul (.x 4) raw650) (.mul jet615 jet28)) (.add (.mul jet52 jet130) (.mul jet28 jet615))) (.add (.add (.mul jet11 jet592) (.mul jet130 jet52)) (.add (.mul jet28 jet615) (.mul jet52 jet130))))))) (.scale w30 (.add (.add (.add (.add (.mul (.x 4) jet637) (.mul jet588 jet28)) (.add (.mul jet34 jet130) (.mul jet28 jet588))) (.add (.add (.mul jet12 jet592) (.mul jet130 jet34)) (.add (.mul jet28 jet588) (.mul jet34 jet130)))) (.add (.add (.add (.mul (.x 6) raw650) (.mul jet615 jet5)) (.add (.mul jet52 jet131) (.mul jet5 jet615))) (.add (.add (.mul jet11 jet624) (.mul jet131 jet52)) (.add (.mul jet5 jet615) (.mul jet52 jet131))))))) (.scale w37 (.add (.add (.add (.add (.mul (.x 6) jet637) (.mul jet588 jet5)) (.add (.mul jet34 jet131) (.mul jet5 jet588))) (.add (.add (.mul jet12 jet624) (.mul jet131 jet34)) (.add (.mul jet5 jet588) (.mul jet34 jet131)))) (.add (.add (.add (.mul (.x 6) jet637) (.mul jet588 jet5)) (.add (.mul jet34 jet131) (.mul jet5 jet588))) (.add (.add (.mul jet12 jet624) (.mul jet131 jet34)) (.add (.mul jet5 jet588) (.mul jet34 jet131))))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.add (.add (.mul (.x 0) raw651) (.mul jet569 jet2)) (.add (.mul jet53 jet143) (.mul jet2 jet569))) (.add (.add (.mul jet29 jet593) (.mul jet143 jet53)) (.add (.mul jet2 jet569) (.mul jet53 jet143)))) (.add (.add (.add (.mul (.x 4) raw652) (.mul jet564 jet28)) (.add (.mul jet54 jet130) (.mul jet28 jet564))) (.add (.add (.mul jet23 jet592) (.mul jet130 jet54)) (.add (.mul jet28 jet564) (.mul jet54 jet130)))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 1) raw653) (.mul jet596 jet19)) (.add (.mul jet55 jet129) (.mul jet19 jet596))) (.add (.add (.mul jet41 jet595) (.mul jet129 jet55)) (.add (.mul jet19 jet596) (.mul jet55 jet129)))) (.add (.add (.add (.mul (.x 3) raw654) (.mul jet616 jet6)) (.add (.mul jet56 jet58) (.mul jet6 jet616))) (.add (.add (.mul jet38 jet594) (.mul jet58 jet56)) (.add (.mul jet6 jet616) (.mul jet56 jet58))))))) (.scale w0 (.add (.add (.add (.add (.mul (.x 3) raw655) (.mul jet576 jet6)) (.add (.mul jet57 jet58) (.mul jet6 jet576))) (.add (.add (.mul jet39 jet594) (.mul jet58 jet57)) (.add (.mul jet6 jet576) (.mul jet57 jet58)))) (.add (.add (.add (.mul (.x 5) raw653) (.mul jet596 jet1)) (.add (.mul jet55 jet128) (.mul jet1 jet596))) (.add (.add (.mul jet41 jet578) (.mul jet128 jet55)) (.add (.mul jet1 jet596) (.mul jet55 jet128))))))))) (.scale negOne raw657)))
def data658 : Step.Table :=
  [(3,[(66,coef5076),(192,coef5077),(4161,coef5078),(8256,coef5079),(262146,coef5080),
     (262272,coef5081),(266241,coef5082),(270336,coef5083),(524352,coef5084),(786432,coef5085),
     (16777281,coef5086),(16781376,coef5087),(17039361,coef5088),(17043456,coef5089),(33554496,coef5090),
     (33816576,coef5091),(1073741889,coef5092),(1073745984,coef5093),(1074003969,coef5094),(1074008064,coef5095),
     (1090519104,coef5096),(1090781184,coef5097),(2147483712,coef5098),(2147745792,coef5099),(68719476801,coef5100),
     (68719480896,coef5101),(68719738881,coef5102),(68719742976,coef5103),(68736254016,coef5104),(68736516096,coef5105),
     (69793218624,coef5106),(69793480704,coef5107),(137438953536,coef5108),(137439215616,coef5109)])]
def raw659 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet614) (.mul jet33 jet2)) (.add (.mul jet10 jet143) (.mul jet2 jet33))) (.add (.add (.mul (.x 1) jet623) (.mul jet82 jet19)) (.add (.mul jet4 jet129) (.mul jet19 jet82)))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))
def raw660 : Step := (.save (.add (.add (.add (.add (.add (.scale w22 (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 4) jet587) (.mul jet27 jet28)) (.add (.mul jet20 jet130) (.mul jet28 jet27))))) (.scale w22 (.add (.add (.add (.mul (.x 1) jet583) (.mul jet63 jet19)) (.add (.mul jet21 jet129) (.mul jet19 jet63))) (.add (.add (.mul (.x 7) jet589) (.mul jet62 jet3)) (.add (.mul jet9 jet69) (.mul jet3 jet62)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet590) (.mul jet18 jet4)) (.add (.mul jet13 jet82) (.mul jet4 jet18))) (.add (.add (.mul (.x 8) jet614) (.mul jet33 jet7)) (.add (.mul jet10 jet115) (.mul jet7 jet33)))))) (.scale w23 (.add (.add (.add (.mul (.x 5) jet583) (.mul jet63 jet1)) (.add (.mul jet21 jet128) (.mul jet1 jet63))) (.add (.add (.mul (.x 7) jet577) (.mul jet61 jet3)) (.add (.mul jet8 jet69) (.mul jet3 jet61)))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet594) (.mul jet58 jet2)) (.add (.mul jet6 jet143) (.mul jet2 jet58))) (.add (.add (.mul (.x 3) jet593) (.mul jet143 jet6)) (.add (.mul jet2 jet58) (.mul jet6 jet143))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet578) (.mul jet128 jet4)) (.add (.mul jet1 jet82) (.mul jet4 jet128))) (.add (.add (.mul (.x 5) jet623) (.mul jet82 jet1)) (.add (.mul jet4 jet128) (.mul jet1 jet82)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet599) (.mul jet115 jet6)) (.add (.mul jet7 jet58) (.mul jet6 jet115))) (.add (.add (.mul (.x 8) jet594) (.mul jet58 jet7)) (.add (.mul jet6 jet115) (.mul jet7 jet58)))))))) (.scale negOne raw659)))
def raw661 : Step := (.save (.add (.scale w51 raw660) (.scale w52 jet634)))
def data661 : Step.Table :=
  [(0,[]),
   (1,[(1,coef460),(4096,coef5110),(16777216,coef1295),(1073741824,coef460)]),
   (2,[(65,coef836),(4160,coef5111),(262145,coef381),(266240,coef5112),(16777280,coef5113),
     (17039360,coef5114),(1073741888,coef549),(1074003968,coef4546),(68719476800,coef5115)])]
def raw662 : Step := (.wrap (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 4) jet587) (.mul jet27 jet28)) (.add (.mul jet20 jet130) (.mul jet28 jet27))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet591) (.mul jet51 jet19)) (.add (.mul jet22 jet129) (.mul jet19 jet51))) (.add (.add (.mul (.x 3) jet589) (.mul jet62 jet6)) (.add (.mul jet9 jet58) (.mul jet6 jet62)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet577) (.mul jet61 jet6)) (.add (.mul jet8 jet58) (.mul jet6 jet61))) (.add (.add (.mul (.x 5) jet591) (.mul jet51 jet1)) (.add (.mul jet22 jet128) (.mul jet1 jet51)))))) (.add (.scale w1 raw661) (.scale w1 jet581))))
def data662 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1280),(4096,coef4654),(16777216,coef5116),(1073741824,coef1280)]),
   (2,[(65,coef5117),(4160,coef5118),(262145,coef5119),(266240,coef5120),(16777280,coef5121),
     (17039360,coef5122),(1073741888,coef5123),(1074003968,coef3841),(68719476800,coef5124)])]

theorem batch20 :
    (((raw650.verify data650 &&
    raw651.verify data651) &&
    (raw652.verify data652 &&
    raw653.verify data653)) &&
    ((raw654.verify data654 &&
    raw655.verify data655) &&
    (raw658.verify data658 &&
    (raw661.verify data661 &&
    raw662.verify data662)))) = true := by
  decide +kernel

def jet650 : Step := raw650.supply data650 (Step.lhs (Step.lhs (Step.lhs batch20)))
def jet651 : Step := raw651.supply data651 (Step.rhs (Step.lhs (Step.lhs batch20)))
def jet652 : Step := raw652.supply data652 (Step.lhs (Step.rhs (Step.lhs batch20)))
def jet653 : Step := raw653.supply data653 (Step.rhs (Step.rhs (Step.lhs batch20)))
def jet654 : Step := raw654.supply data654 (Step.lhs (Step.lhs (Step.rhs batch20)))
def jet655 : Step := raw655.supply data655 (Step.rhs (Step.lhs (Step.rhs batch20)))
def jet658 : Step := raw658.supply data658 (Step.lhs (Step.rhs (Step.rhs batch20)))
def jet661 : Step := raw661.supply data661 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch20))))
def jet662 : Step := raw662.supply data662 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch20))))

end
end Ericksen.AppendixJ.Contact
