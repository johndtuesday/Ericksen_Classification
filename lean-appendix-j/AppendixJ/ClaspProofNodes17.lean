import AppendixJ.ClaspProofNodes16

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw566 : Step := (.save (.add (.add (.add (.mul (.x 0) jet18) (.mul jet13 jet2)) (.add (.mul (.x 1) jet115) (.mul jet7 jet19))) (.add (.mul (.x 2) jet67) (.mul jet14 jet4))))
def raw567 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet61) (.mul jet8 jet19)) (.add (.mul (.x 5) jet62) (.mul jet9 jet1)))) (.scale w28 (.add (.add (.mul (.x 2) jet33) (.mul jet10 jet4)) (.add (.mul (.x 2) jet33) (.mul jet10 jet4))))) (.scale w29 (.add (.add (.mul (.x 2) jet52) (.mul jet11 jet4)) (.add (.mul (.x 4) jet33) (.mul jet10 jet28))))) (.scale w30 (.add (.add (.mul (.x 2) jet34) (.mul jet12 jet4)) (.add (.mul (.x 6) jet33) (.mul jet10 jet5))))) (.scale w31 (.add (.add (.mul (.x 4) jet52) (.mul jet11 jet28)) (.add (.mul (.x 4) jet52) (.mul jet11 jet28))))) (.scale w32 (.add (.add (.mul (.x 6) jet34) (.mul jet12 jet5)) (.add (.mul (.x 6) jet34) (.mul jet12 jet5))))) (.scale w1 (.add (.add (.mul (.x 8) jet18) (.mul jet13 jet7)) (.add (.mul (.x 8) jet18) (.mul jet13 jet7))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet128) (.mul jet1 jet2)) (.add (.mul (.x 5) jet143) (.mul jet2 jet1)))) (.scale w1 (.add (.add (.mul (.x 2) jet69) (.mul jet3 jet4)) (.add (.mul (.x 7) jet82) (.mul jet4 jet3))))) (.scale w3 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet115) (.mul jet7 jet1)) (.add (.mul (.x 8) jet128) (.mul jet1 jet7))))))) (.scale negOne raw566)))
def raw568 : Step := (.save (.scale w55 raw567))
def raw569 : Step := (.save (.add (.add (.scale w38 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5)))) (.scale w24 (.add (.add (.mul (.x 4) jet69) (.mul jet3 jet28)) (.add (.mul (.x 7) jet130) (.mul jet28 jet3))))) (.scale w50 raw568)))
def data569 : Step.Table :=
  [(0,[]),
   (1,[(64,coef217)]),
   (2,[(128,coef273),(4097,coef380),(8192,coef1725),(16777217,coef380),(16781312,coef4299),
     (33554432,coef1554),(1073741825,coef845),(1073745920,coef440),(1090519040,coef217),(2147483648,coef3276)]),
   (3,[(66,coef2909),(192,coef4300),(4161,coef4301),(8256,coef4302),(262272,coef4303),
     (266241,coef1925),(270336,coef169),(524352,coef399),(16777281,coef4304),(16781376,coef4305),
     (17039361,coef1925),(17043456,coef381),(33554496,coef4306),(33816576,coef2292),(1073741889,coef4307),
     (1073745984,coef4308),(1074003969,coef2399),(1074008064,coef1365),(1090519104,coef4309),(1090781184,coef4310),
     (2147483712,coef4311),(2147745792,coef4312),(68719476801,w50),(68719480896,coef4313),(68719738881,coef189),
     (68719742976,coef860),(68736254016,coef4314),(68736516096,coef1570),(69793218624,coef4315),(69793480704,coef4316),
     (137438953536,coef2932)])]
def raw570 : Step := (.save (.add (.zero) (.scale w1 raw568)))
def data570 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1081)]),
   (2,[(128,coef4317),(4097,coef1463),(8192,coef4318),(16777217,coef1463),(16781312,coef4319),
     (33554432,coef4320),(1073741825,coef1572),(1073745920,coef4321),(1090519040,coef1620),(2147483648,coef3018)]),
   (3,[(66,coef4322),(192,coef4323),(4161,coef4324),(8256,coef4325),(262272,coef4326),
     (266241,coef3702),(270336,coef4327),(524352,coef1177),(16777281,coef4328),(16781376,coef4329),
     (17039361,coef3702),(17043456,coef4330),(33554496,coef4331),(33816576,coef4332),(1073741889,coef4333),
     (1073745984,coef4334),(1074003969,coef3012),(1074008064,coef4335),(1090519104,coef4336),(1090781184,coef4337),
     (2147483712,coef4338),(2147745792,coef1639),(68719476801,w47),(68719480896,coef4339),(68719738881,coef4340),
     (68719742976,coef4341),(68736254016,coef4342),(68736516096,coef4343),(69793218624,coef4344),(69793480704,coef4345),
     (137438953536,coef4346)])]
def raw571 : Step := (.save (.add (.add (.add (.mul (.x 0) jet51) (.mul jet22 jet2)) (.add (.mul (.x 1) jet58) (.mul jet6 jet19))) (.add (.mul (.x 2) jet55) (.mul jet41 jet4))))
def raw572 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet63) (.mul jet21 jet2)) (.add (.mul (.x 7) jet27) (.mul jet20 jet3)))) (.scale w1 (.add (.add (.mul (.x 1) jet34) (.mul jet12 jet19)) (.add (.mul (.x 6) jet62) (.mul jet9 jet5))))) (.scale w1 (.add (.add (.mul (.x 3) jet18) (.mul jet13 jet6)) (.add (.mul (.x 8) jet51) (.mul jet22 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet34) (.mul jet12 jet1)) (.add (.mul (.x 6) jet61) (.mul jet8 jet5))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w1 (.add (.add (.mul (.x 1) jet58) (.mul jet6 jet19)) (.add (.mul (.x 3) jet129) (.mul jet19 jet6))))) (.scale w0 (.add (.add (.mul (.x 3) jet128) (.mul jet1 jet6)) (.add (.mul (.x 5) jet58) (.mul jet6 jet1))))))) (.scale negOne raw571)))
def raw573 : Step := (.save (.add (.add (.add (.mul (.x 0) jet63) (.mul jet21 jet2)) (.add (.mul (.x 1) jet69) (.mul jet3 jet19))) (.add (.mul (.x 2) jet68) (.mul jet35 jet4))))
def raw574 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet63) (.mul jet21 jet2)) (.add (.mul (.x 7) jet27) (.mul jet20 jet3)))) (.scale w2 (.add (.add (.mul (.x 1) jet34) (.mul jet12 jet19)) (.add (.mul (.x 6) jet62) (.mul jet9 jet5))))) (.scale w0 (.add (.add (.mul (.x 7) jet18) (.mul jet13 jet3)) (.add (.mul (.x 8) jet63) (.mul jet21 jet7))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w2 (.add (.add (.mul (.x 1) jet58) (.mul jet6 jet19)) (.add (.mul (.x 3) jet129) (.mul jet19 jet6))))) (.scale w1 (.add (.add (.mul (.x 4) jet115) (.mul jet7 jet28)) (.add (.mul (.x 8) jet130) (.mul jet28 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet69) (.mul jet3 jet1)) (.add (.mul (.x 7) jet128) (.mul jet1 jet3))))))) (.scale negOne raw573)))
def raw575 : Step := (.save (.add (.add (.add (.scale w1 raw572) (.scale w1 raw574)) (.scale w47 jet117)) (.scale w44 jet122)))
def data575 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef241),(4160,coef4347),(262145,coef1077),(266240,coef174),(16777280,coef4348),
     (1073741888,coef4349),(68719476800,coef775)])]
def raw576 : Step := (.save (.add (.zero) (.scale w1 raw575)))
def data576 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef241),(4160,coef4347),(262145,coef1077),(266240,coef174),(16777280,coef4348),
     (1073741888,coef4349),(68719476800,coef775)])]
def raw577 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet115) (.mul jet7 jet2)) (.add (.mul (.x 8) jet143) (.mul jet2 jet7)))) (.scale w13 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet130) (.mul jet28 jet4)) (.add (.mul (.x 4) jet82) (.mul jet4 jet28))))) (.scale w14 (.add (.add (.mul (.x 2) jet131) (.mul jet5 jet4)) (.add (.mul (.x 6) jet82) (.mul jet4 jet5))))) (.scale w15 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w1 (.add (.add (.mul (.x 5) jet128) (.mul jet1 jet1)) (.add (.mul (.x 5) jet128) (.mul jet1 jet1))))) (.scale w16 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.zero)))
def data577 : Step.Table :=
  [(0,[]),
   (1,[(64,coef282)]),
   (2,[(2,coef4350),(128,coef4351),(4097,coef4352),(8192,coef4353),(262208,coef4354),
     (524288,w0),(16777217,coef4355),(16781312,coef4356),(33554432,coef4357),(1073741825,coef4358),
     (1073745920,coef4359),(1090519040,coef4360),(2147483648,coef4361),(68719476737,coef1340),(68736253952,coef60)]),
   (3,[(66,coef4362),(192,coef4363),(4161,coef4364),(8256,coef4365),(262146,coef2),
     (262272,coef4366),(266241,coef4367),(270336,coef4368),(524352,coef4369),(16777281,coef4370),
     (16781376,coef4371),(17039361,coef4372),(17043456,coef4373),(33554496,coef4374),(33816576,coef4375),
     (1073741889,coef4376),(1073745984,coef4377),(1074003969,coef4378),(1074008064,coef4379),(1090519104,coef4380),
     (1090781184,coef4381),(2147483712,coef4382),(2147745792,coef4383),(68719476801,coef1348),(68719480896,coef4384),
     (68719738881,coef34),(68719742976,w5),(68736254016,coef4385),(68736516096,coef316),(69793218624,coef4386),
     (69793480704,coef4387),(137438953536,coef4388)])]
def raw578 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet115) (.mul jet7 jet19)) (.add (.mul (.x 8) jet129) (.mul jet19 jet7)))) (.scale w2 (.add (.add (.mul (.x 2) jet58) (.mul jet6 jet4)) (.add (.mul (.x 3) jet82) (.mul jet4 jet6))))) (.scale w3 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet115) (.mul jet7 jet1)) (.add (.mul (.x 8) jet128) (.mul jet1 jet7))))) (.scale w44 raw568)))
def data578 : Step.Table :=
  [(0,[]),
   (1,[(64,coef577)]),
   (2,[(2,coef183),(128,coef4389),(4097,coef4390),(8192,coef4391),(262208,coef59),
     (524288,coef955),(16777217,coef4392),(16781312,coef4393),(33554432,coef4394),(1073741825,coef4395),
     (1073745920,coef4396),(1090519040,coef4397),(2147483648,coef4398),(68719476737,coef4399),(68719480832,coef1081),
     (68736253952,coef964)]),
   (3,[(66,coef4400),(192,coef4401),(4161,coef4402),(8256,coef4403),(262146,coef4350),
     (262272,coef4404),(266241,coef4405),(270336,coef4406),(786432,coef1286),(16777281,coef4407),
     (16781376,coef4408),(17039361,coef4409),(17043456,coef4410),(33554496,coef4411),(33816576,coef4412),
     (1073741889,coef4413),(1073745984,coef4414),(1074003969,coef4415),(1074008064,coef4416),(1090519104,coef4417),
     (1090781184,coef4418),(2147483712,coef4419),(2147745792,coef4420),(68719476801,coef4354),(68719480896,coef4421),
     (68719738881,coef4422),(68719742976,coef4423),(68736254016,coef4424),(68736516096,coef1619),(69793218624,coef4425),
     (69793480704,coef67),(137438953536,coef4426)])]
def raw579 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw577) (.mul jet61 jet6)) (.add (.mul jet8 jet58) (.mul jet6 jet61))) (.add (.add (.mul (.x 4) raw578) (.mul jet128 jet28)) (.add (.mul jet1 jet130) (.mul jet28 jet128)))) (.add (.add (.mul (.x 5) raw576) (.mul jet57 jet1)) (.add (.mul jet39 jet128) (.mul jet1 jet57)))))
def raw580 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.add (.mul (.x 0) jet563) (.mul jet67 jet2)) (.add (.mul jet14 jet143) (.mul jet2 jet67))) (.add (.add (.mul (.x 8) jet564) (.mul jet54 jet7)) (.add (.mul jet23 jet115) (.mul jet7 jet54))))) (.scale w13 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) raw569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53))) (.add (.add (.mul (.x 4) jet565) (.mul jet81 jet28)) (.add (.mul jet44 jet130) (.mul jet28 jet81)))))) (.scale w14 (.add (.add (.add (.mul (.x 2) raw570) (.mul jet80 jet4)) (.add (.mul jet40 jet82) (.mul jet4 jet80))) (.add (.add (.mul (.x 6) jet565) (.mul jet81 jet5)) (.add (.mul jet44 jet131) (.mul jet5 jet81)))))) (.scale w15 (.add (.add (.add (.mul (.x 4) raw569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) raw569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw576) (.mul jet57 jet1)) (.add (.mul jet39 jet128) (.mul jet1 jet57))) (.add (.add (.mul (.x 5) raw576) (.mul jet57 jet1)) (.add (.mul jet39 jet128) (.mul jet1 jet57)))))) (.scale w16 (.add (.add (.add (.mul (.x 6) raw570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) raw570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))))) (.scale negOne raw579)))
def raw581 : Step := (.wrap (.scale w47 raw580))
def data581 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef934),(4160,coef4427),(262145,coef1264),(266240,coef4428),(16777280,coef4429),
     (17039360,coef946),(1073741888,coef1236),(1074003968,coef380),(68719476800,coef1644)])]
def raw582 : Step := (.save (.add (.add (.add (.scale w47 raw574) (.scale w47 jet145)) (.scale w1 jet117)) (.scale w1 jet160)))
def data582 : Step.Table :=
  [(0,[]),
   (1,[(1,coef236),(4096,coef457),(16777216,coef964),(1073741824,coef236)]),
   (2,[(65,w45),(4160,coef4430),(262145,coef4431),(266240,coef1273),(16777280,coef4432),
     (17039360,coef236),(1073741888,coef1275),(1074003968,coef159),(68719476800,coef4433)])]
def raw583 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w2 (.add (.add (.mul (.x 1) jet58) (.mul jet6 jet19)) (.add (.mul (.x 3) jet129) (.mul jet19 jet6))))) (.scale w1 (.add (.add (.mul (.x 4) jet115) (.mul jet7 jet28)) (.add (.mul (.x 8) jet130) (.mul jet28 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet69) (.mul jet3 jet1)) (.add (.mul (.x 7) jet128) (.mul jet1 jet3))))) (.scale w47 raw582)))
def data583 : Step.Table :=
  [(0,[]),
   (1,[(1,coef946),(4096,coef2414),(16777216,w26),(1073741824,coef946)]),
   (2,[(65,coef1470),(4160,coef4434),(262145,coef159),(266240,coef4435),(16777280,coef4436),
     (17039360,coef3978),(1073741888,coef347),(1074003968,coef2972),(68719476800,coef4437)])]
def raw584 : Step := (.save (.add (.add (.add (.mul (.x 0) jet27) (.mul jet20 jet2)) (.add (.mul (.x 1) jet143) (.mul jet2 jet19))) (.add (.mul (.x 2) jet54) (.mul jet23 jet4))))
def raw585 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet27) (.mul jet20 jet2)) (.add (.mul (.x 0) jet27) (.mul jet20 jet2)))) (.scale w17 (.add (.add (.mul (.x 2) jet33) (.mul jet10 jet4)) (.add (.mul (.x 2) jet33) (.mul jet10 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet34) (.mul jet12 jet4)) (.add (.mul (.x 6) jet33) (.mul jet10 jet5))))) (.scale w18 (.add (.add (.mul (.x 3) jet63) (.mul jet21 jet6)) (.add (.mul (.x 7) jet51) (.mul jet22 jet3))))) (.scale w19 (.add (.add (.mul (.x 4) jet52) (.mul jet11 jet28)) (.add (.mul (.x 4) jet52) (.mul jet11 jet28))))) (.scale w20 (.add (.add (.mul (.x 4) jet34) (.mul jet12 jet28)) (.add (.mul (.x 6) jet52) (.mul jet11 jet5))))) (.scale w21 (.add (.add (.mul (.x 6) jet34) (.mul jet12 jet5)) (.add (.mul (.x 6) jet34) (.mul jet12 jet5))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet129) (.mul jet19 jet2)) (.add (.mul (.x 1) jet143) (.mul jet2 jet19)))) (.scale w1 (.add (.add (.mul (.x 0) jet128) (.mul jet1 jet2)) (.add (.mul (.x 5) jet143) (.mul jet2 jet1))))) (.scale w2 (.add (.add (.mul (.x 1) jet115) (.mul jet7 jet19)) (.add (.mul (.x 8) jet129) (.mul jet19 jet7))))) (.scale w3 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet115) (.mul jet7 jet1)) (.add (.mul (.x 8) jet128) (.mul jet1 jet7))))))) (.scale negOne raw584)))
def raw586 : Step := (.save (.add (.scale w1 raw585) (.scale w47 raw567)))
def raw587 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet129) (.mul jet19 jet2)) (.add (.mul (.x 1) jet143) (.mul jet2 jet19)))) (.scale w1 (.add (.add (.mul (.x 0) jet128) (.mul jet1 jet2)) (.add (.mul (.x 5) jet143) (.mul jet2 jet1))))) (.scale w2 (.add (.add (.mul (.x 1) jet115) (.mul jet7 jet19)) (.add (.mul (.x 8) jet129) (.mul jet19 jet7))))) (.scale w3 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet115) (.mul jet7 jet1)) (.add (.mul (.x 8) jet128) (.mul jet1 jet7))))) (.add (.scale w1 raw586) (.scale w44 raw568))))
def data587 : Step.Table :=
  [(0,[(0,coef4438)]),
   (1,[(262144,coef1168)]),
   (2,[(2,coef4439),(128,coef4440),(4097,coef4441),(8192,coef4442),(262208,coef1303),
     (524288,coef3935),(16777217,coef4443),(16781312,coef4444),(33554432,coef4445),(1073741825,coef4446),
     (1073745920,coef4447),(1090519040,coef4448),(2147483648,coef4449),(68719476737,coef52),(68719480832,coef4450),
     (68736253952,coef4451),(69793218560,coef4452),(137438953472,coef4453)])]
def raw588 : Step := (.wrap (.add (.add (.scale w0 (.add (.add (.mul (.x 1) jet131) (.mul jet5 jet19)) (.add (.mul (.x 6) jet129) (.mul jet19 jet5)))) (.scale w0 (.add (.add (.mul (.x 5) jet131) (.mul jet5 jet1)) (.add (.mul (.x 6) jet128) (.mul jet1 jet5))))) (.zero)))
def data588 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4454),(16777216,coef4454),(1073741824,coef1463)]),
   (2,[(4160,coef4455),(266240,coef4456),(16777280,w66),(17039360,coef4456),(1073741888,coef1041),
     (1074003968,coef1571),(68719476800,coef58)])]
def raw589 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) jet129) (.mul jet19 jet19)) (.add (.mul (.x 1) jet129) (.mul jet19 jet19)))) (.scale w4 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet130) (.mul jet28 jet4)) (.add (.mul (.x 4) jet82) (.mul jet4 jet28))))) (.scale w6 (.add (.add (.mul (.x 3) jet69) (.mul jet3 jet6)) (.add (.mul (.x 7) jet58) (.mul jet6 jet3))))) (.scale w7 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w8 (.add (.add (.mul (.x 4) jet131) (.mul jet5 jet28)) (.add (.mul (.x 6) jet130) (.mul jet28 jet5))))) (.scale w9 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.zero)))
def data589 : Step.Table :=
  [(0,[(0,coef1081)]),
   (1,[(262144,coef3018)]),
   (2,[(2,coef3459),(128,coef4457),(4097,coef4458),(8192,coef4459),(262208,coef4460),
     (524288,coef1286),(16777217,coef4461),(16781312,coef4462),(33554432,coef4463),(1073741825,coef3466),
     (1073745920,coef4464),(1090519040,coef4465),(2147483648,coef4466),(68719476737,w47),(68719480832,coef3348),
     (68736253952,coef3470),(137438953472,coef3471)])]
def raw590 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet128) (.mul jet1 jet2)) (.add (.mul (.x 5) jet143) (.mul jet2 jet1)))) (.scale w1 (.add (.add (.mul (.x 2) jet69) (.mul jet3 jet4)) (.add (.mul (.x 7) jet82) (.mul jet4 jet3))))) (.scale w3 (.add (.add (.mul (.x 3) jet131) (.mul jet5 jet6)) (.add (.mul (.x 6) jet58) (.mul jet6 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet115) (.mul jet7 jet1)) (.add (.mul (.x 8) jet128) (.mul jet1 jet7))))) (.scale w44 raw568)))
def data590 : Step.Table :=
  [(0,[]),
   (1,[(64,coef577)]),
   (2,[(2,coef811),(128,coef4467),(4097,coef4468),(8192,coef4469),(262208,coef723),
     (524288,coef249),(16777217,coef4470),(16781312,coef4471),(33554432,coef4472),(1073741825,coef4473),
     (1073745920,coef4474),(1090519040,coef4475),(2147483648,coef4476),(68719476737,coef4399),(68719480832,coef557),
     (68736253952,w26),(69793218560,coef60)]),
   (3,[(66,coef4477),(192,coef4478),(4161,coef4479),(8256,coef4480),(262146,coef487),
     (262272,coef4481),(266241,coef4482),(270336,coef4483),(524352,coef4484),(786432,w0),
     (16777281,coef4485),(16781376,coef4486),(17039361,coef4487),(17043456,coef4488),(33554496,coef4489),
     (33816576,coef4490),(1073741889,coef4491),(1073745984,coef4492),(1074003969,coef4493),(1074008064,coef4494),
     (1090519104,coef4495),(1090781184,coef4496),(2147483712,coef4497),(2147745792,coef4498),(68719476801,coef558),
     (68719480896,coef1465),(68719738881,coef4422),(68719742976,coef4499),(68736254016,coef1303),(68736516096,coef61),
     (69793218624,coef4500),(69793480704,coef4501),(137438953536,coef4502)])]
def raw591 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w1 (.add (.add (.mul (.x 1) jet58) (.mul jet6 jet19)) (.add (.mul (.x 3) jet129) (.mul jet19 jet6))))) (.scale w0 (.add (.add (.mul (.x 3) jet128) (.mul jet1 jet6)) (.add (.mul (.x 5) jet58) (.mul jet6 jet1))))) (.add (.scale w1 raw582) (.scale w1 raw575))))
def data591 : Step.Table :=
  [(0,[]),
   (1,[(1,coef163),(4096,coef1718),(16777216,w69),(1073741824,coef163)]),
   (2,[(65,coef321),(4160,coef4503),(262145,coef3012),(266240,coef4504),(16777280,coef4505),
     (17039360,coef4506),(1073741888,coef321),(1074003968,coef3496),(68719476800,coef4507)])]
def raw592 : Step := (.wrap (.add (.add (.scale w24 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w0 (.add (.add (.mul (.x 4) jet115) (.mul jet7 jet28)) (.add (.mul (.x 8) jet130) (.mul jet28 jet7))))) (.zero)))
def data592 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[])]
def raw593 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet143) (.mul jet2 jet2)) (.add (.mul (.x 0) jet143) (.mul jet2 jet2)))) (.scale w17 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet131) (.mul jet5 jet4)) (.add (.mul (.x 6) jet82) (.mul jet4 jet5))))) (.scale w18 (.add (.add (.mul (.x 3) jet69) (.mul jet3 jet6)) (.add (.mul (.x 7) jet58) (.mul jet6 jet3))))) (.scale w19 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w20 (.add (.add (.mul (.x 4) jet131) (.mul jet5 jet28)) (.add (.mul (.x 6) jet130) (.mul jet28 jet5))))) (.scale w21 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.zero)))
def data593 : Step.Table :=
  [(0,[(0,coef4508)]),
   (1,[]),
   (2,[(2,coef4509),(4097,coef4510),(8192,coef4511),(16777217,coef4512),(16781312,coef4513),
     (33554432,coef4514),(1073741825,coef4515),(1073745920,coef4516),(1090519040,coef4517),(2147483648,coef4518),
     (68719480832,coef4519),(68736253952,coef4519),(69793218560,coef4520),(137438953472,coef4521)])]
def raw594 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet69) (.mul jet3 jet2)) (.add (.mul (.x 7) jet143) (.mul jet2 jet3)))) (.scale w1 (.add (.add (.mul (.x 1) jet131) (.mul jet5 jet19)) (.add (.mul (.x 6) jet129) (.mul jet19 jet5))))) (.scale w1 (.add (.add (.mul (.x 3) jet115) (.mul jet7 jet6)) (.add (.mul (.x 8) jet58) (.mul jet6 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet131) (.mul jet5 jet1)) (.add (.mul (.x 6) jet128) (.mul jet1 jet5))))) (.scale w1 jet164)))
def data594 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1542),(4096,coef4522),(16777216,coef4523),(1073741824,coef1542)]),
   (2,[(65,coef1303),(4160,coef4524),(262145,coef3845),(266240,coef1463),(16777280,coef4525),
     (17039360,coef4526),(1073741888,coef4527),(1074003968,coef4299),(68719476800,coef4528)])]
def raw595 : Step := (.wrap (.add (.zero) (.scale w1 raw586)))
def data595 : Step.Table :=
  [(0,[(0,coef4529)]),
   (1,[(262144,coef4530)]),
   (2,[(2,coef4531),(128,coef4532),(4097,coef4533),(8192,coef4534),(262208,coef615),
     (524288,coef4535),(16777217,coef4536),(16781312,coef4537),(33554432,coef4538),(1073741825,coef2031),
     (1073745920,coef4539),(1090519040,coef4540),(2147483648,coef4541),(68719476737,coef60),(68719480832,coef4542),
     (68736253952,coef1463),(69793218560,coef4543),(137438953472,coef4544)])]
def raw596 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet115) (.mul jet7 jet2)) (.add (.mul (.x 8) jet143) (.mul jet2 jet7)))) (.scale w34 (.add (.add (.mul (.x 2) jet82) (.mul jet4 jet4)) (.add (.mul (.x 2) jet82) (.mul jet4 jet4))))) (.scale w35 (.add (.add (.mul (.x 2) jet131) (.mul jet5 jet4)) (.add (.mul (.x 6) jet82) (.mul jet4 jet5))))) (.scale w2 (.add (.add (.mul (.x 3) jet58) (.mul jet6 jet6)) (.add (.mul (.x 3) jet58) (.mul jet6 jet6))))) (.scale w36 (.add (.add (.mul (.x 4) jet130) (.mul jet28 jet28)) (.add (.mul (.x 4) jet130) (.mul jet28 jet28))))) (.scale w30 (.add (.add (.mul (.x 4) jet131) (.mul jet5 jet28)) (.add (.mul (.x 6) jet130) (.mul jet28 jet5))))) (.scale w37 (.add (.add (.mul (.x 6) jet131) (.mul jet5 jet5)) (.add (.mul (.x 6) jet131) (.mul jet5 jet5))))) (.zero)))
def data596 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4545)]),
   (2,[(2,coef4546),(128,coef4547),(4097,coef4548),(8192,coef4549),(262208,coef4550),
     (524288,w66),(16777217,coef4551),(16781312,coef4552),(33554432,coef4553),(1073741825,coef4554),
     (1073745920,coef4555),(1090519040,coef4556),(2147483648,coef4557),(68719476737,coef577),(68719480832,coef4558)]),
   (3,[(66,coef2222),(192,coef4559),(4161,coef4560),(8256,coef4561),(262146,coef4562),
     (262272,coef4563),(266241,coef4564),(270336,coef4565),(524352,coef2069),(16777281,coef4566),
     (16781376,coef4567),(17039361,coef4568),(17043456,coef4569),(33554496,coef4570),(33816576,coef4571),
     (1073741889,coef4572),(1073745984,coef4573),(1074003969,coef4574),(1074008064,coef4575),(1090519104,coef4576),
     (1090781184,coef4577),(2147483712,coef4578),(2147745792,coef4579),(68719476801,coef4580),(68719480896,coef4581),
     (68719738881,coef1303),(68719742976,coef4582),(68736254016,coef4583),(68736516096,coef3686),(69793218624,coef4584),
     (69793480704,coef4585),(137438953536,coef4586)])]
def raw597 : Step := (.wrap (.add (.add (.add (.add (.mul (.x 0) raw591) (.mul jet51 jet2)) (.add (.mul jet22 jet143) (.mul jet2 jet51))) (.add (.add (.mul (.x 1) raw594) (.mul jet58 jet19)) (.add (.mul jet6 jet129) (.mul jet19 jet58)))) (.add (.add (.mul (.x 2) raw596) (.mul jet55 jet4)) (.add (.mul jet41 jet82) (.mul jet4 jet55)))))
def data597 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3704),(16777216,coef3704)]),
   (2,[(65,coef649),(4160,coef4587),(262145,coef4588),(266240,coef4589),(16777280,coef4590),
     (17039360,coef4591),(1073741888,coef4592),(1074003968,coef981),(68719476800,coef4593)])]

theorem batch17 :
    ((((raw569.verify data569 &&
    raw570.verify data570) &&
    (raw575.verify data575 &&
    (raw576.verify data576 &&
    raw577.verify data577))) &&
    ((raw578.verify data578 &&
    raw581.verify data581) &&
    (raw582.verify data582 &&
    (raw583.verify data583 &&
    raw587.verify data587)))) &&
    (((raw588.verify data588 &&
    raw589.verify data589) &&
    (raw590.verify data590 &&
    (raw591.verify data591 &&
    raw592.verify data592))) &&
    ((raw593.verify data593 &&
    raw594.verify data594) &&
    (raw595.verify data595 &&
    (raw596.verify data596 &&
    raw597.verify data597))))) = true := by
  decide +kernel

def jet569 : Step := raw569.supply data569 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch17))))
def jet570 : Step := raw570.supply data570 (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch17))))
def jet575 : Step := raw575.supply data575 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch17))))
def jet576 : Step := raw576.supply data576 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch17)))))
def jet577 : Step := raw577.supply data577 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch17)))))
def jet578 : Step := raw578.supply data578 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch17))))
def jet581 : Step := raw581.supply data581 (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch17))))
def jet582 : Step := raw582.supply data582 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch17))))
def jet583 : Step := raw583.supply data583 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch17)))))
def jet587 : Step := raw587.supply data587 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch17)))))
def jet588 : Step := raw588.supply data588 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch17))))
def jet589 : Step := raw589.supply data589 (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch17))))
def jet590 : Step := raw590.supply data590 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch17))))
def jet591 : Step := raw591.supply data591 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch17)))))
def jet592 : Step := raw592.supply data592 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch17)))))
def jet593 : Step := raw593.supply data593 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch17))))
def jet594 : Step := raw594.supply data594 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch17))))
def jet595 : Step := raw595.supply data595 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch17))))
def jet596 : Step := raw596.supply data596 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch17)))))
def jet597 : Step := raw597.supply data597 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch17)))))

end
end Ericksen.AppendixJ.Contact
