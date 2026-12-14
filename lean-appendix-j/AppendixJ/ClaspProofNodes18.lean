import AppendixJ.ClaspProofNodes17

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/- Coefficients used in the last two spatial derivatives. -/
def raw598 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet583) (.mul jet63 jet2)) (.add (.mul jet21 jet143) (.mul jet2 jet63))) (.add (.add (.mul (.x 7) jet587) (.mul jet27 jet3)) (.add (.mul jet20 jet69) (.mul jet3 jet27))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet588) (.mul jet34 jet19)) (.add (.mul jet12 jet129) (.mul jet19 jet34))) (.add (.add (.mul (.x 6) jet589) (.mul jet62 jet5)) (.add (.mul jet9 jet131) (.mul jet5 jet62)))))) (.scale w1 (.add (.add (.add (.mul (.x 3) jet590) (.mul jet18 jet6)) (.add (.mul jet13 jet58) (.mul jet6 jet18))) (.add (.add (.mul (.x 8) jet591) (.mul jet51 jet7)) (.add (.mul jet22 jet115) (.mul jet7 jet51)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet588) (.mul jet34 jet1)) (.add (.mul jet12 jet128) (.mul jet1 jet34))) (.add (.add (.mul (.x 6) jet577) (.mul jet61 jet5)) (.add (.mul jet8 jet131) (.mul jet5 jet61)))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet592) (.mul jet130 jet2)) (.add (.mul jet28 jet143) (.mul jet2 jet130))) (.add (.add (.mul (.x 4) jet593) (.mul jet143 jet28)) (.add (.mul jet2 jet130) (.mul jet28 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet594) (.mul jet58 jet19)) (.add (.mul jet6 jet129) (.mul jet19 jet58))) (.add (.add (.mul (.x 3) jet595) (.mul jet129 jet6)) (.add (.mul jet19 jet58) (.mul jet6 jet129)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet578) (.mul jet128 jet6)) (.add (.mul jet1 jet58) (.mul jet6 jet128))) (.add (.add (.mul (.x 5) jet594) (.mul jet58 jet1)) (.add (.mul jet6 jet128) (.mul jet1 jet58)))))))) (.scale negOne jet597)))
def raw599 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet128) (.mul jet1 jet19)) (.add (.mul (.x 5) jet129) (.mul jet19 jet1)))) (.scale w28 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w29 (.add (.add (.mul (.x 2) jet130) (.mul jet28 jet4)) (.add (.mul (.x 4) jet82) (.mul jet4 jet28))))) (.scale w30 (.add (.add (.mul (.x 2) jet131) (.mul jet5 jet4)) (.add (.mul (.x 6) jet82) (.mul jet4 jet5))))) (.scale w31 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w32 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.scale w1 (.add (.add (.mul (.x 8) jet115) (.mul jet7 jet7)) (.add (.mul (.x 8) jet115) (.mul jet7 jet7))))) (.zero)))
def data599 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4594)]),
   (2,[(2,coef4595),(128,coef4596),(4097,coef4597),(8192,coef4598),(262208,coef4599),
     (524288,coef312),(16777217,coef4600),(16781312,coef4601),(33554432,coef4602),(1073741825,coef4603),
     (1073745920,coef4604),(1090519040,coef4605),(2147483648,coef4606),(68719476737,coef4607),(68719480832,coef4608),
     (68736253952,coef4519),(69793218560,coef1278)]),
   (3,[(66,coef4609),(192,coef4610),(4161,coef4611),(8256,coef4612),(262146,coef860),
     (262272,coef4613),(266241,coef4614),(270336,coef4615),(524352,coef4616),(786432,coef519),
     (16777281,coef4617),(16781376,coef4618),(17039361,coef4619),(17043456,coef4620),(33554496,coef4621),
     (33816576,coef4622),(1073741889,coef4623),(1073745984,coef4624),(1074003969,coef4625),(1074008064,coef4626),
     (1090519104,coef4627),(1090781184,coef4628),(2147483712,coef4629),(2147745792,coef4630),(68719476801,coef4631),
     (68719480896,coef4632),(68719738881,coef4633),(68719742976,coef4634),(68736254016,coef4635),(68736516096,coef4636),
     (69793218624,coef4637),(69793480704,coef4638),(137438953536,coef4639)])]
def raw600 : Step := (.save (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet69) (.mul jet3 jet2)) (.add (.mul (.x 7) jet143) (.mul jet2 jet3)))) (.scale w2 (.add (.add (.mul (.x 1) jet131) (.mul jet5 jet19)) (.add (.mul (.x 6) jet129) (.mul jet19 jet5))))) (.scale w0 (.add (.add (.mul (.x 7) jet115) (.mul jet7 jet3)) (.add (.mul (.x 8) jet69) (.mul jet3 jet7))))) (.add (.scale w47 jet164) (.scale w1 jet198))))
def data600 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1622),(4096,coef4640),(16777216,coef4641),(1073741824,coef1622)]),
   (2,[(65,coef901),(4160,coef4642),(262145,coef4643),(266240,coef1540),(16777280,coef4644),
     (17039360,coef4645),(1073741888,coef138),(1074003968,coef4646),(68719476800,coef4647)])]
def raw601 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet128) (.mul jet1 jet19)) (.add (.mul (.x 5) jet129) (.mul jet19 jet1)))) (.scale w40 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w41 (.add (.add (.mul (.x 2) jet130) (.mul jet28 jet4)) (.add (.mul (.x 4) jet82) (.mul jet4 jet28))))) (.scale w42 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w30 (.add (.add (.mul (.x 4) jet131) (.mul jet5 jet28)) (.add (.mul (.x 6) jet130) (.mul jet28 jet5))))) (.scale w43 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.scale w2 (.add (.add (.mul (.x 7) jet69) (.mul jet3 jet3)) (.add (.mul (.x 7) jet69) (.mul jet3 jet3))))) (.zero)))
def data601 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4648)]),
   (2,[(2,coef1726),(128,coef4649),(4097,coef4650),(8192,coef4651),(262208,coef4652),
     (524288,coef318),(16777217,coef4653),(16781312,coef4654),(33554432,coef4655),(1073741825,coef4656),
     (1073745920,coef4657),(1090519040,coef4658),(2147483648,coef67),(68719476737,coef1656),(68719480832,coef4659)]),
   (3,[(66,coef4660),(192,coef4661),(4161,coef4662),(8256,coef4663),(262146,coef1557),
     (262272,coef4664),(266241,coef4665),(270336,coef4666),(524352,coef4667),(786432,coef649),
     (16777281,coef4668),(16781376,coef4669),(17039361,coef4670),(17043456,coef4671),(33554496,coef4672),
     (33816576,coef4673),(1073741889,coef4674),(1073745984,coef4675),(1074003969,coef4676),(1074008064,coef4677),
     (1090519104,coef4678),(1090781184,coef4679),(2147483712,coef4680),(2147745792,coef4681),(68719476801,coef4682),
     (68719480896,coef4683),(68719738881,coef4684),(68719742976,coef433),(68736254016,coef4685),(68736516096,coef4686),
     (69793218624,coef4687),(69793480704,coef4688),(137438953536,coef4689)])]
def raw602 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet583) (.mul jet63 jet2)) (.add (.mul jet21 jet143) (.mul jet2 jet63))) (.add (.add (.mul (.x 1) raw600) (.mul jet69 jet19)) (.add (.mul jet3 jet129) (.mul jet19 jet69)))) (.add (.add (.mul (.x 2) raw601) (.mul jet68 jet4)) (.add (.mul jet35 jet82) (.mul jet4 jet68)))))
def raw603 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet583) (.mul jet63 jet2)) (.add (.mul jet21 jet143) (.mul jet2 jet63))) (.add (.add (.mul (.x 7) jet587) (.mul jet27 jet3)) (.add (.mul jet20 jet69) (.mul jet3 jet27))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet588) (.mul jet34 jet19)) (.add (.mul jet12 jet129) (.mul jet19 jet34))) (.add (.add (.mul (.x 6) jet589) (.mul jet62 jet5)) (.add (.mul jet9 jet131) (.mul jet5 jet62)))))) (.scale w0 (.add (.add (.add (.mul (.x 7) jet590) (.mul jet18 jet3)) (.add (.mul jet13 jet69) (.mul jet3 jet18))) (.add (.add (.mul (.x 8) jet583) (.mul jet63 jet7)) (.add (.mul jet21 jet115) (.mul jet7 jet63)))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet592) (.mul jet130 jet2)) (.add (.mul jet28 jet143) (.mul jet2 jet130))) (.add (.add (.mul (.x 4) jet593) (.mul jet143 jet28)) (.add (.mul jet2 jet130) (.mul jet28 jet143))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet594) (.mul jet58 jet19)) (.add (.mul jet6 jet129) (.mul jet19 jet58))) (.add (.add (.mul (.x 3) jet595) (.mul jet129 jet6)) (.add (.mul jet19 jet58) (.mul jet6 jet129)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) raw599) (.mul jet115 jet28)) (.add (.mul jet7 jet130) (.mul jet28 jet115))) (.add (.add (.mul (.x 8) jet592) (.mul jet130 jet7)) (.add (.mul jet28 jet115) (.mul jet7 jet130)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw600) (.mul jet69 jet1)) (.add (.mul jet3 jet128) (.mul jet1 jet69))) (.add (.add (.mul (.x 7) jet578) (.mul jet128 jet3)) (.add (.mul jet1 jet69) (.mul jet3 jet128)))))))) (.scale negOne raw602)))
def data603 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1081),(4096,coef4690),(16777216,coef4691),(1073741824,coef4692)]),
   (2,[(65,coef4693),(4160,coef4694),(262145,coef4695),(266240,coef4696),(16777280,coef4697),
     (17039360,coef4698),(1073741888,coef4699),(1074003968,coef4700),(68719476800,coef4701)])]
def raw604 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet590) (.mul jet18 jet6)) (.add (.mul jet13 jet58) (.mul jet6 jet18))) (.add (.add (.mul (.x 4) raw599) (.mul jet115 jet28)) (.add (.mul jet7 jet130) (.mul jet28 jet115)))) (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67)))))
def raw605 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet576) (.mul jet57 jet2)) (.add (.mul jet39 jet143) (.mul jet2 jet57))) (.add (.add (.mul (.x 5) jet564) (.mul jet54 jet1)) (.add (.mul jet23 jet128) (.mul jet1 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 2) raw601) (.mul jet68 jet4)) (.add (.mul jet35 jet82) (.mul jet4 jet68))) (.add (.add (.mul (.x 7) jet565) (.mul jet81 jet3)) (.add (.mul jet44 jet69) (.mul jet3 jet81)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet570) (.mul jet80 jet6)) (.add (.mul jet40 jet58) (.mul jet6 jet80))) (.add (.add (.mul (.x 6) jet596) (.mul jet55 jet5)) (.add (.mul jet41 jet131) (.mul jet5 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67))) (.add (.add (.mul (.x 8) jet576) (.mul jet57 jet7)) (.add (.mul jet39 jet115) (.mul jet7 jet57)))))))) (.scale negOne raw604)))
def data605 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef4702),(4160,coef4703),(262145,coef4704),(266240,coef4705),(16777280,coef4706),
     (17039360,coef3014),(1073741888,coef4707),(1074003968,coef164),(68719476800,coef4708)])]
def raw606 : Step := (.save (.add (.add (.scale w38 (.add (.add (.mul (.x 3) jet34) (.mul jet12 jet6)) (.add (.mul (.x 6) jet51) (.mul jet22 jet5)))) (.scale w24 (.add (.add (.mul (.x 4) jet63) (.mul jet21 jet28)) (.add (.mul (.x 7) jet52) (.mul jet11 jet3))))) (.scale w50 jet168)))
def data606 : Step.Table :=
  [(0,[]),
   (1,[(64,coef176)])]
def raw607 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet61) (.mul jet8 jet2)) (.add (.mul (.x 5) jet27) (.mul jet20 jet1)))) (.scale w1 (.add (.add (.mul (.x 2) jet63) (.mul jet21 jet4)) (.add (.mul (.x 7) jet33) (.mul jet10 jet3))))) (.scale w3 (.add (.add (.mul (.x 3) jet34) (.mul jet12 jet6)) (.add (.mul (.x 6) jet51) (.mul jet22 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet18) (.mul jet13 jet1)) (.add (.mul (.x 8) jet61) (.mul jet8 jet7))))) (.scale w44 jet168)))
def data607 : Step.Table :=
  [(0,[])]
def raw608 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet61) (.mul jet8 jet19)) (.add (.mul (.x 5) jet62) (.mul jet9 jet1)))) (.scale w28 (.add (.add (.mul (.x 2) jet33) (.mul jet10 jet4)) (.add (.mul (.x 2) jet33) (.mul jet10 jet4))))) (.scale w29 (.add (.add (.mul (.x 2) jet52) (.mul jet11 jet4)) (.add (.mul (.x 4) jet33) (.mul jet10 jet28))))) (.scale w30 (.add (.add (.mul (.x 2) jet34) (.mul jet12 jet4)) (.add (.mul (.x 6) jet33) (.mul jet10 jet5))))) (.scale w31 (.add (.add (.mul (.x 4) jet52) (.mul jet11 jet28)) (.add (.mul (.x 4) jet52) (.mul jet11 jet28))))) (.scale w32 (.add (.add (.mul (.x 6) jet34) (.mul jet12 jet5)) (.add (.mul (.x 6) jet34) (.mul jet12 jet5))))) (.scale w1 (.add (.add (.mul (.x 8) jet18) (.mul jet13 jet7)) (.add (.mul (.x 8) jet18) (.mul jet13 jet7))))) (.zero)))
def data608 : Step.Table :=
  [(0,[]),
   (1,[(64,coef577)])]
def raw609 : Step := (.save (.add (.add (.add (.add (.mul (.x 6) raw607) (.mul jet111 jet5)) (.add (.mul jet13 jet34) (.mul jet12 jet18))) (.add (.add (.mul (.x 7) raw608) (.mul jet112 jet3)) (.add (.mul jet7 jet63) (.mul jet21 jet115)))) (.add (.add (.mul (.x 8) jet191) (.mul jet110 jet7)) (.add (.mul jet14 jet18) (.mul jet13 jet67)))))
def raw610 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet433) (.mul jet98 jet19)) (.add (.mul jet39 jet62) (.mul jet9 jet57))) (.add (.add (.mul (.x 5) jet190) (.mul jet102 jet1)) (.add (.mul jet38 jet61) (.mul jet8 jet56))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet434) (.mul jet103 jet4)) (.add (.mul jet44 jet33) (.mul jet10 jet81))) (.add (.add (.mul (.x 2) jet434) (.mul jet103 jet4)) (.add (.mul jet44 jet33) (.mul jet10 jet81)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) raw606) (.mul jet107 jet4)) (.add (.mul jet29 jet33) (.mul jet10 jet53))) (.add (.add (.mul (.x 4) jet434) (.mul jet103 jet28)) (.add (.mul jet44 jet52) (.mul jet11 jet81)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet189) (.mul jet108 jet4)) (.add (.mul jet40 jet33) (.mul jet10 jet80))) (.add (.add (.mul (.x 6) jet434) (.mul jet103 jet5)) (.add (.mul jet44 jet34) (.mul jet12 jet81)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) raw606) (.mul jet107 jet28)) (.add (.mul jet29 jet52) (.mul jet11 jet53))) (.add (.add (.mul (.x 4) raw606) (.mul jet107 jet28)) (.add (.mul jet29 jet52) (.mul jet11 jet53)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet189) (.mul jet108 jet5)) (.add (.mul jet40 jet34) (.mul jet12 jet80))) (.add (.add (.mul (.x 6) jet189) (.mul jet108 jet5)) (.add (.mul jet40 jet34) (.mul jet12 jet80)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet191) (.mul jet110 jet7)) (.add (.mul jet14 jet18) (.mul jet13 jet67))) (.add (.add (.mul (.x 8) jet191) (.mul jet110 jet7)) (.add (.mul jet14 jet18) (.mul jet13 jet67)))))))) (.scale negOne raw609)))
def data610 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef71),(4160,coef4709),(262145,coef4710),(266240,coef4711),(16777280,coef4712),
     (17039360,coef1542),(1073741888,coef4713),(1074003968,coef839),(68719476800,coef4714)])]
def raw611 : Step := (.save (.add (.add (.add (.mul (.x 0) jet182) (.mul jet109 jet2)) (.add (.mul (.x 1) jet198) (.mul jet66 jet19))) (.add (.mul (.x 2) jet134) (.mul jet120 jet4))))
def data611 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef355),(4160,coef4715),(262145,coef4299),(266240,coef4716),(16777280,coef4717),
     (17039360,coef4718),(1073741888,coef338),(1074003968,coef163)])]
def raw612 : Step := (.save (.add (.add (.scale w58 (.wrap raw610)) (.scale w59 (.wrap raw605))) (.scale w58 raw611)))
def data612 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef4535),(4160,coef4719),(262145,coef4720),(266240,coef4721),(16777280,coef4722),
     (1073741888,coef4723),(68719476800,coef4724)])]
def raw613 : Step := (.wrap (.add (.add (.add (.scale w1 raw598) (.scale w1 raw603)) (.scale w47 raw605)) (.scale w44 raw612)))
def data613 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef4725),(4160,coef4726),(262145,coef3861),(266240,coef4727),(16777280,coef4728),
     (17039360,coef1542),(1073741888,coef4729),(1074003968,coef839),(68719476800,coef729)])]
def raw614 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet58) (.mul jet6 jet2)) (.add (.mul (.x 3) jet143) (.mul jet2 jet6)))) (.scale w10 (.add (.add (.mul (.x 1) jet131) (.mul jet5 jet19)) (.add (.mul (.x 6) jet129) (.mul jet19 jet5))))) (.scale w0 (.add (.add (.mul (.x 2) jet128) (.mul jet1 jet4)) (.add (.mul (.x 5) jet82) (.mul jet4 jet1))))) (.scale w10 (.add (.add (.mul (.x 3) jet115) (.mul jet7 jet6)) (.add (.mul (.x 8) jet58) (.mul jet6 jet7))))) (.scale w45 jet164)))
def data614 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef1456),(16777216,coef1456)]),
   (2,[(4160,coef1457),(16777280,coef1459),(1074003968,coef4730),(68719476800,coef1041)])]
def raw615 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) jet58) (.mul jet6 jet2)) (.add (.mul (.x 3) jet143) (.mul jet2 jet6)))) (.scale w0 (.add (.add (.mul (.x 1) jet130) (.mul jet28 jet19)) (.add (.mul (.x 4) jet129) (.mul jet19 jet28))))) (.scale w11 (.add (.add (.mul (.x 1) jet131) (.mul jet5 jet19)) (.add (.mul (.x 6) jet129) (.mul jet19 jet5))))) (.scale w11 (.add (.add (.mul (.x 3) jet115) (.mul jet7 jet6)) (.add (.mul (.x 8) jet58) (.mul jet6 jet7))))) (.scale w46 jet164)))
def data615 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3935),(16777216,coef3935)]),
   (2,[(4160,coef826),(16777280,coef549),(1074003968,coef1825),(68719476800,coef233)])]
def raw616 : Step := (.save (.add (.zero) (.scale w1 jet582)))
def data616 : Step.Table :=
  [(0,[]),
   (1,[(1,coef236),(4096,coef457),(16777216,coef964),(1073741824,coef236)]),
   (2,[(65,w45),(4160,coef4430),(262145,coef4431),(266240,coef1273),(16777280,coef4432),
     (17039360,coef236),(1073741888,coef1275),(1074003968,coef159),(68719476800,coef4433)])]
def raw617 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet591) (.mul jet51 jet6)) (.add (.mul jet22 jet58) (.mul jet6 jet51))) (.add (.add (.mul (.x 4) jet594) (.mul jet58 jet28)) (.add (.mul jet6 jet130) (.mul jet28 jet58)))) (.add (.add (.mul (.x 5) jet596) (.mul jet55 jet1)) (.add (.mul jet41 jet128) (.mul jet1 jet55)))))
def raw618 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.mul (.x 0) jet590) (.mul jet18 jet2)) (.add (.mul jet13 jet143) (.mul jet2 jet18))) (.add (.add (.mul (.x 8) jet587) (.mul jet27 jet7)) (.add (.mul jet20 jet115) (.mul jet7 jet27))))) (.scale w34 (.add (.add (.add (.mul (.x 2) raw614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33))) (.add (.add (.mul (.x 2) raw614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33)))))) (.scale w35 (.add (.add (.add (.mul (.x 2) jet588) (.mul jet34 jet4)) (.add (.mul jet12 jet82) (.mul jet4 jet34))) (.add (.add (.mul (.x 6) raw614) (.mul jet33 jet5)) (.add (.mul jet10 jet131) (.mul jet5 jet33)))))) (.scale w2 (.add (.add (.add (.mul (.x 3) jet591) (.mul jet51 jet6)) (.add (.mul jet22 jet58) (.mul jet6 jet51))) (.add (.add (.mul (.x 3) jet591) (.mul jet51 jet6)) (.add (.mul jet22 jet58) (.mul jet6 jet51)))))) (.scale w36 (.add (.add (.add (.mul (.x 4) raw615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52))) (.add (.add (.mul (.x 4) raw615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet588) (.mul jet34 jet28)) (.add (.mul jet12 jet130) (.mul jet28 jet34))) (.add (.add (.mul (.x 6) raw615) (.mul jet52 jet5)) (.add (.mul jet11 jet131) (.mul jet5 jet52)))))) (.scale w37 (.add (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34))) (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34)))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet569) (.mul jet53 jet2)) (.add (.mul jet29 jet143) (.mul jet2 jet53))) (.add (.add (.mul (.x 4) jet564) (.mul jet54 jet28)) (.add (.mul jet23 jet130) (.mul jet28 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet596) (.mul jet55 jet19)) (.add (.mul jet41 jet129) (.mul jet19 jet55))) (.add (.add (.mul (.x 3) raw616) (.mul jet56 jet6)) (.add (.mul jet38 jet58) (.mul jet6 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet576) (.mul jet57 jet6)) (.add (.mul jet39 jet58) (.mul jet6 jet57))) (.add (.add (.mul (.x 5) jet596) (.mul jet55 jet1)) (.add (.mul jet41 jet128) (.mul jet1 jet55)))))))) (.scale negOne raw617)))
def raw619 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet583) (.mul jet63 jet6)) (.add (.mul jet21 jet58) (.mul jet6 jet63))) (.add (.add (.mul (.x 4) raw600) (.mul jet69 jet28)) (.add (.mul jet3 jet130) (.mul jet28 jet69)))) (.add (.add (.mul (.x 5) raw601) (.mul jet68 jet1)) (.add (.mul jet35 jet128) (.mul jet1 jet68)))))
def raw620 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.add (.mul (.x 1) jet577) (.mul jet61 jet19)) (.add (.mul jet8 jet129) (.mul jet19 jet61))) (.add (.add (.mul (.x 5) jet589) (.mul jet62 jet1)) (.add (.mul jet9 jet128) (.mul jet1 jet62))))) (.scale w40 (.add (.add (.add (.mul (.x 2) raw614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33))) (.add (.add (.mul (.x 2) raw614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33)))))) (.scale w41 (.add (.add (.add (.mul (.x 2) raw615) (.mul jet52 jet4)) (.add (.mul jet11 jet82) (.mul jet4 jet52))) (.add (.add (.mul (.x 4) raw614) (.mul jet33 jet28)) (.add (.mul jet10 jet130) (.mul jet28 jet33)))))) (.scale w42 (.add (.add (.add (.mul (.x 4) raw615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52))) (.add (.add (.mul (.x 4) raw615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet588) (.mul jet34 jet28)) (.add (.mul jet12 jet130) (.mul jet28 jet34))) (.add (.add (.mul (.x 6) raw615) (.mul jet52 jet5)) (.add (.mul jet11 jet131) (.mul jet5 jet52)))))) (.scale w43 (.add (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34))) (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34)))))) (.scale w2 (.add (.add (.add (.mul (.x 7) jet583) (.mul jet63 jet3)) (.add (.mul jet21 jet69) (.mul jet3 jet63))) (.add (.add (.mul (.x 7) jet583) (.mul jet63 jet3)) (.add (.mul jet21 jet69) (.mul jet3 jet63)))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet569) (.mul jet53 jet2)) (.add (.mul jet29 jet143) (.mul jet2 jet53))) (.add (.add (.mul (.x 4) jet564) (.mul jet54 jet28)) (.add (.mul jet23 jet130) (.mul jet28 jet54))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet596) (.mul jet55 jet19)) (.add (.mul jet41 jet129) (.mul jet19 jet55))) (.add (.add (.mul (.x 3) raw616) (.mul jet56 jet6)) (.add (.mul jet38 jet58) (.mul jet6 jet56)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) jet563) (.mul jet67 jet28)) (.add (.mul jet14 jet130) (.mul jet28 jet67))) (.add (.add (.mul (.x 8) jet569) (.mul jet53 jet7)) (.add (.mul jet29 jet115) (.mul jet7 jet53)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw601) (.mul jet68 jet1)) (.add (.mul jet35 jet128) (.mul jet1 jet68))) (.add (.add (.mul (.x 7) jet576) (.mul jet57 jet3)) (.add (.mul jet39 jet69) (.mul jet3 jet57)))))))) (.scale negOne raw619)))
def data620 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4731)]),
   (2,[(2,coef4732),(128,coef4733),(4097,coef4734),(8192,coef4735),(262208,coef4736),
     (524288,coef4737),(16777217,coef4738),(16781312,coef4739),(33554432,coef4740),(1073741825,coef4741),
     (1073745920,coef4742),(1090519040,coef4743),(2147483648,coef4744),(68719476737,coef4745),(68719480832,coef4746),
     (68736253952,coef4747),(69793218560,coef950),(137438953472,w60)]),
   (3,[(66,coef4748),(192,coef4749),(4161,coef4750),(8256,coef4751),(262146,coef805),
     (262272,coef4752),(266241,coef4753),(270336,coef4754),(524352,coef4755),(786432,coef552),
     (16777281,coef4756),(16781376,coef4757),(17039361,coef4758),(17043456,coef4759),(33554496,coef4760),
     (33816576,coef4761),(1073741889,coef4762),(1073745984,coef4763),(1074003969,coef4764),(1074008064,coef4765),
     (1090519104,coef4766),(1090781184,coef4767),(2147483712,coef4768),(2147745792,coef4769),(68719476801,coef4770),
     (68719480896,coef4771),(68719738881,coef4772),(68719742976,coef4773),(68736254016,coef4774),(68736516096,coef4775),
     (69793218624,coef4776),(69793480704,coef4777),(137438953536,coef4778),(137439215616,coef778)])]
def raw621 : Step := (.wrap (.add (.scale w1 raw618) (.scale w1 raw620)))
def data621 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef4189),(128,coef4779),(4097,coef4780),(8192,coef4781),(262208,coef4782),
     (524288,coef4783),(16777217,coef4784),(16781312,coef4785),(33554432,coef4786),(1073741825,coef1235),
     (1073745920,coef4787),(1090519040,coef4788),(2147483648,coef4789)]),
   (3,[(66,coef141),(192,coef4790),(4161,coef4791),(8256,coef4792),(262146,coef4793),
     (262272,coef4794),(266241,coef4795),(270336,coef4796),(524352,coef4797),(786432,coef4798),
     (16777281,coef4799),(16781376,coef4800),(17039361,coef4801),(17043456,coef4802),(33554496,coef4803),
     (33816576,coef4804),(1073741889,coef4805),(1073745984,coef4806),(1074003969,coef4807),(1074008064,coef4808),
     (1090519104,coef4809),(1090781184,coef4810),(2147483712,coef4811),(2147745792,coef4812),(68719476801,coef4813),
     (68719480896,coef4814),(68719738881,coef4815),(68719742976,coef4816),(68736254016,coef4817),(68736516096,coef4818),
     (69793218624,coef4819),(69793480704,coef4820),(137438953536,coef4821)])]

theorem batch18 :
    ((((raw599.verify data599 &&
    raw600.verify data600) &&
    (raw601.verify data601 &&
    raw603.verify data603)) &&
    ((raw605.verify data605 &&
    raw606.verify data606) &&
    (raw607.verify data607 &&
    raw608.verify data608))) &&
    (((raw610.verify data610 &&
    raw611.verify data611) &&
    (raw612.verify data612 &&
    raw613.verify data613)) &&
    ((raw614.verify data614 &&
    raw615.verify data615) &&
    (raw616.verify data616 &&
    (raw620.verify data620 &&
    raw621.verify data621))))) = true := by
  decide +kernel

def jet599 : Step := raw599.supply data599 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch18))))
def jet600 : Step := raw600.supply data600 (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch18))))
def jet601 : Step := raw601.supply data601 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch18))))
def jet603 : Step := raw603.supply data603 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch18))))
def jet605 : Step := raw605.supply data605 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch18))))
def jet606 : Step := raw606.supply data606 (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch18))))
def jet607 : Step := raw607.supply data607 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch18))))
def jet608 : Step := raw608.supply data608 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch18))))
def jet610 : Step := raw610.supply data610 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch18))))
def jet611 : Step := raw611.supply data611 (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch18))))
def jet612 : Step := raw612.supply data612 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch18))))
def jet613 : Step := raw613.supply data613 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch18))))
def jet614 : Step := raw614.supply data614 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch18))))
def jet615 : Step := raw615.supply data615 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch18))))
def jet616 : Step := raw616.supply data616 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch18))))
def jet620 : Step := raw620.supply data620 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch18)))))
def jet621 : Step := raw621.supply data621 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch18)))))

end
end Ericksen.AppendixJ.Contact
