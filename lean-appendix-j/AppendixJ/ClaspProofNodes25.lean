import AppendixJ.ClaspProofNodes24

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw717 : Step := (.save (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 0) jet569) (.mul jet53 jet2)) (.add (.mul jet29 jet143) (.mul jet2 jet53))) (.add (.add (.mul (.x 4) jet564) (.mul jet54 jet28)) (.add (.mul jet23 jet130) (.mul jet28 jet54))))) (.scale w0 (.add (.add (.add (.mul (.x 4) jet563) (.mul jet67 jet28)) (.add (.mul jet14 jet130) (.mul jet28 jet67))) (.add (.add (.mul (.x 8) jet569) (.mul jet53 jet7)) (.add (.mul jet29 jet115) (.mul jet7 jet53)))))) (.zero)))
def data717 : Step.Table :=
  [(0,[]),
   (1,[(64,coef3935)]),
   (3,[(66,coef5016),(192,coef5616),(4161,coef5617),(8256,coef5618),(262272,coef1091),
     (266241,coef5013),(270336,coef1440),(524352,coef444),(16777281,coef5619),(16781376,coef5620),
     (17039361,coef5013),(17043456,coef1725),(33554496,coef5621),(33816576,coef5552),(1073741889,coef5622),
     (1073745984,coef5623),(1074003969,coef5624),(1074008064,coef5625),(1090519104,coef5626),(1090781184,coef5627),
     (2147483712,coef5628),(2147745792,coef5629),(68719476801,coef64),(68719480896,coef5630),(68719738881,coef1570),
     (68719742976,coef5039),(68736254016,coef5631),(68736516096,coef5632),(69793218624,coef5633),(69793480704,coef5634),
     (137438953536,coef5635)])]
def raw718 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 0) jet53) (.mul jet29 jet2)) (.add (.mul (.x 4) jet54) (.mul jet23 jet28)))) (.scale w0 (.add (.add (.mul (.x 4) jet67) (.mul jet14 jet28)) (.add (.mul (.x 8) jet53) (.mul jet29 jet7))))) (.zero)))
def data718 : Step.Table :=
  [(0,[]),
   (1,[(64,coef217)]),
   (3,[(66,coef5636),(192,coef5637),(4161,coef5638),(8256,coef5639),(262272,coef5640),
     (524352,coef369),(16777281,coef5641),(16781376,coef5642),(33554496,coef5643),(1073741889,coef5644),
     (1073745984,coef5645),(1074003969,coef2399),(1074008064,coef2109),(1090519104,coef5646),(1090781184,coef5647),
     (2147483712,coef5648),(2147745792,coef5649),(68719476801,coef397),(68719480896,coef5650),(68719738881,coef419),
     (68736254016,coef5650),(68736516096,coef860),(69793218624,coef5651),(69793480704,coef5652),(137438953536,coef5653)])]
def raw719 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet564) (.mul jet54 jet2)) (.add (.mul jet23 jet143) (.mul jet2 jet54))) (.add (.add (.mul (.x 0) jet564) (.mul jet54 jet2)) (.add (.mul jet23 jet143) (.mul jet2 jet54))))) (.scale w17 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet570) (.mul jet80 jet4)) (.add (.mul jet40 jet82) (.mul jet4 jet80))) (.add (.add (.mul (.x 6) jet565) (.mul jet81 jet5)) (.add (.mul jet44 jet131) (.mul jet5 jet81)))))) (.scale w18 (.add (.add (.add (.mul (.x 3) jet601) (.mul jet68 jet6)) (.add (.mul jet35 jet58) (.mul jet6 jet68))) (.add (.add (.mul (.x 7) jet596) (.mul jet55 jet3)) (.add (.mul jet41 jet69) (.mul jet3 jet55)))))) (.scale w19 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w20 (.add (.add (.add (.mul (.x 4) jet570) (.mul jet80 jet28)) (.add (.mul jet40 jet130) (.mul jet28 jet80))) (.add (.add (.mul (.x 6) jet569) (.mul jet53 jet5)) (.add (.mul jet29 jet131) (.mul jet5 jet53)))))) (.scale w21 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.zero)))
def data719 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4641),(4096,coef5654),(16777216,coef5655),(1073741824,coef4691)])]
def raw720 : Step := (.save (.scale w56 jet703))
def raw721 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet601) (.mul jet68 jet2)) (.add (.mul jet35 jet143) (.mul jet2 jet68))) (.add (.add (.mul (.x 7) jet564) (.mul jet54 jet3)) (.add (.mul jet23 jet69) (.mul jet3 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet570) (.mul jet80 jet19)) (.add (.mul jet40 jet129) (.mul jet19 jet80))) (.add (.add (.mul (.x 6) jet616) (.mul jet56 jet5)) (.add (.mul jet38 jet131) (.mul jet5 jet56)))))) (.scale w1 (.add (.add (.add (.mul (.x 3) jet563) (.mul jet67 jet6)) (.add (.mul jet14 jet58) (.mul jet6 jet67))) (.add (.add (.mul (.x 8) jet596) (.mul jet55 jet7)) (.add (.mul jet41 jet115) (.mul jet7 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet570) (.mul jet80 jet1)) (.add (.mul jet40 jet128) (.mul jet1 jet80))) (.add (.add (.mul (.x 6) jet576) (.mul jet57 jet5)) (.add (.mul jet39 jet131) (.mul jet5 jet57)))))) (.scale w1 raw720)))
def data721 : Step.Table :=
  [(0,[]),
   (1,[(64,coef5043)]),
   (2,[(2,coef5656),(128,coef5657),(4097,coef5658),(8192,coef5659),(262208,coef5660),
     (16777217,coef5661),(16781312,coef5662),(33554432,coef5663),(1073741825,coef5664),(1073745920,coef5665),
     (1090519040,coef5666),(2147483648,coef5667),(68719476737,coef4746),(68719480832,coef5668)]),
   (3,[(66,coef5669),(192,coef5670),(4161,coef5671),(8256,coef5672),(262146,coef5673),
     (262272,coef5674),(266241,coef5675),(270336,coef5676),(524352,coef5677),(786432,coef728),
     (16777281,coef5678),(16781376,coef5679),(17039361,coef5680),(17043456,coef5681),(33554496,coef5682),
     (33816576,coef5683),(1073741889,coef5684),(1073745984,coef5685),(1074003969,coef5686),(1074008064,coef5687),
     (1090519104,coef5688),(1090781184,coef5689),(2147483712,coef5690),(2147745792,coef5691),(68719476801,coef5692),
     (68719480896,coef5693),(68719738881,coef5694),(68719742976,coef5695),(68736254016,coef5696),(68736516096,coef5072),
     (69793218624,coef5697),(69793480704,coef5074),(137438953536,coef5698)])]
def raw722 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet68) (.mul jet35 jet2)) (.add (.mul (.x 7) jet54) (.mul jet23 jet3)))) (.scale w1 (.add (.add (.mul (.x 1) jet80) (.mul jet40 jet19)) (.add (.mul (.x 6) jet56) (.mul jet38 jet5))))) (.scale w1 (.add (.add (.mul (.x 3) jet67) (.mul jet14 jet6)) (.add (.mul (.x 8) jet55) (.mul jet41 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet80) (.mul jet40 jet1)) (.add (.mul (.x 6) jet57) (.mul jet39 jet5))))) (.scale w1 jet85)))
def data722 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4545)]),
   (2,[(2,coef3268),(128,coef5699),(4097,coef4548),(8192,coef5700),(262208,coef4550),
     (524288,w66),(16777217,coef5701),(16781312,coef5702),(33554432,coef5703),(1073741825,coef5704),
     (1073745920,coef5705),(1090519040,coef5706),(2147483648,coef5707),(68719476737,coef577),(68719480832,coef4558)]),
   (3,[(66,coef5708),(192,coef5709),(4161,coef5710),(8256,coef5711),(262146,coef5712),
     (262272,coef5713),(266241,coef5714),(270336,coef5715),(524352,coef5716),(16777281,coef5717),
     (16781376,coef5718),(17039361,coef5719),(17043456,coef5720),(33554496,coef5721),(33816576,coef5722),
     (1073741889,coef5723),(1073745984,coef5724),(1074003969,coef5725),(1074008064,coef5726),(1090519104,coef5727),
     (1090781184,coef5728),(2147483712,coef5729),(2147745792,coef5730),(68719476801,coef5731),(68719480896,coef5732),
     (68719738881,coef5733),(68719742976,coef5734),(68736254016,coef5735),(68736516096,coef5736),(69793218624,coef5737),
     (69793480704,coef5738),(137438953536,coef5739)])]
def raw723 : Step := (.save (.add (.zero) (.scale w1 (.wrap jet647))))
def data723 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1468),(4096,coef4991),(16777216,coef4992),(1073741824,coef3692)]),
   (2,[(65,coef4993),(4160,coef4994),(262145,coef4995),(266240,coef4996),(16777280,coef4997),
     (17039360,coef4998),(1073741888,coef4999),(1074003968,coef2832),(68719476800,coef5000)])]
def raw724 : Step := (.save (.add (.zero) (.scale w1 (.wrap jet160))))
def data724 : Step.Table :=
  [(0,[]),
   (1,[(1,coef249),(4096,coef312),(16777216,w26),(1073741824,coef58)]),
   (2,[(65,w45),(4160,coef1271),(262145,coef1272),(266240,coef1273),(16777280,coef1274),
     (17039360,coef160),(1073741888,coef1275),(1074003968,coef65),(68719476800,coef1276)])]
def raw725 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet576) (.mul jet57 jet19)) (.add (.mul jet39 jet129) (.mul jet19 jet57))) (.add (.add (.mul (.x 5) jet616) (.mul jet56 jet1)) (.add (.mul jet38 jet128) (.mul jet1 jet56))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53))) (.add (.add (.mul (.x 4) jet565) (.mul jet81 jet28)) (.add (.mul jet44 jet130) (.mul jet28 jet81)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet570) (.mul jet80 jet4)) (.add (.mul jet40 jet82) (.mul jet4 jet80))) (.add (.add (.mul (.x 6) jet565) (.mul jet81 jet5)) (.add (.mul jet44 jet131) (.mul jet5 jet81)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet563) (.mul jet67 jet7)) (.add (.mul jet14 jet115) (.mul jet7 jet67))) (.add (.add (.mul (.x 8) jet563) (.mul jet67 jet7)) (.add (.mul jet14 jet115) (.mul jet7 jet67)))))) (.zero)))
def raw726 : Step := (.save (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet601) (.mul jet68 jet2)) (.add (.mul jet35 jet143) (.mul jet2 jet68))) (.add (.add (.mul (.x 7) jet564) (.mul jet54 jet3)) (.add (.mul jet23 jet69) (.mul jet3 jet54))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet570) (.mul jet80 jet19)) (.add (.mul jet40 jet129) (.mul jet19 jet80))) (.add (.add (.mul (.x 6) jet616) (.mul jet56 jet5)) (.add (.mul jet38 jet131) (.mul jet5 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 7) jet563) (.mul jet67 jet3)) (.add (.mul jet14 jet69) (.mul jet3 jet67))) (.add (.add (.mul (.x 8) jet601) (.mul jet68 jet7)) (.add (.mul jet35 jet115) (.mul jet7 jet68)))))) (.add (.scale w47 raw720) (.scale w1 jet706))))
def raw727 : Step := (.save (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet68) (.mul jet35 jet2)) (.add (.mul (.x 7) jet54) (.mul jet23 jet3)))) (.scale w2 (.add (.add (.mul (.x 1) jet80) (.mul jet40 jet19)) (.add (.mul (.x 6) jet56) (.mul jet38 jet5))))) (.scale w0 (.add (.add (.mul (.x 7) jet67) (.mul jet14 jet3)) (.add (.mul (.x 8) jet68) (.mul jet35 jet7))))) (.add (.scale w47 jet85) (.scale w1 jet134))))
def raw728 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 1) jet563) (.mul jet67 jet19)) (.add (.mul jet14 jet129) (.mul jet19 jet67))) (.add (.add (.mul (.x 8) jet616) (.mul jet56 jet7)) (.add (.mul jet38 jet115) (.mul jet7 jet56))))) (.scale w2 (.add (.add (.add (.mul (.x 2) jet596) (.mul jet55 jet4)) (.add (.mul jet41 jet82) (.mul jet4 jet55))) (.add (.add (.mul (.x 3) jet565) (.mul jet81 jet6)) (.add (.mul jet44 jet58) (.mul jet6 jet81)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet570) (.mul jet80 jet6)) (.add (.mul jet40 jet58) (.mul jet6 jet80))) (.add (.add (.mul (.x 6) jet596) (.mul jet55 jet5)) (.add (.mul jet41 jet131) (.mul jet5 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67))) (.add (.add (.mul (.x 8) jet576) (.mul jet57 jet7)) (.add (.mul jet39 jet115) (.mul jet7 jet57)))))) (.scale w44 (.wrap jet612))))
def data728 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef5740),(4160,coef5741),(262145,coef3861),(266240,coef4727),(16777280,coef5742),
     (17039360,coef1542),(1073741888,coef5743),(1074003968,coef839),(68719476800,coef729)])]
def raw729 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet67) (.mul jet14 jet19)) (.add (.mul (.x 8) jet56) (.mul jet38 jet7)))) (.scale w2 (.add (.add (.mul (.x 2) jet55) (.mul jet41 jet4)) (.add (.mul (.x 3) jet81) (.mul jet44 jet6))))) (.scale w3 (.add (.add (.mul (.x 3) jet80) (.mul jet40 jet6)) (.add (.mul (.x 6) jet55) (.mul jet41 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet67) (.mul jet14 jet1)) (.add (.mul (.x 8) jet57) (.mul jet39 jet7))))) (.scale w44 (.wrap jet122))))
def data729 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef721),(4160,coef5744),(262145,coef1077),(266240,coef174),(16777280,coef5745),
     (1073741888,w33),(68719476800,coef775)])]
def raw730 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.add (.mul (.x 1) jet576) (.mul jet57 jet19)) (.add (.mul jet39 jet129) (.mul jet19 jet57))) (.add (.add (.mul (.x 5) jet616) (.mul jet56 jet1)) (.add (.mul jet38 jet128) (.mul jet1 jet56))))) (.scale w40 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w41 (.add (.add (.add (.mul (.x 2) jet569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53))) (.add (.add (.mul (.x 4) jet565) (.mul jet81 jet28)) (.add (.mul jet44 jet130) (.mul jet28 jet81)))))) (.scale w42 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet570) (.mul jet80 jet28)) (.add (.mul jet40 jet130) (.mul jet28 jet80))) (.add (.add (.mul (.x 6) jet569) (.mul jet53 jet5)) (.add (.mul jet29 jet131) (.mul jet5 jet53)))))) (.scale w43 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.scale w2 (.add (.add (.add (.mul (.x 7) jet601) (.mul jet68 jet3)) (.add (.mul jet35 jet69) (.mul jet3 jet68))) (.add (.add (.mul (.x 7) jet601) (.mul jet68 jet3)) (.add (.mul jet35 jet69) (.mul jet3 jet68)))))) (.zero)))
def raw731 : Step := (.save (.add (.add (.add (.add (.add (.mul (.x 0) jet709) (.mul jet710 jet2)) (.add (.mul jet249 jet143) (.mul jet2 jet710))) (.add (.add (.mul jet21 jet564) (.mul jet54 jet63)) (.add (.mul jet23 jet583) (.mul jet63 jet54)))) (.add (.add (.add (.mul (.x 1) raw726) (.mul raw727 jet19)) (.add (.mul jet237 jet129) (.mul jet19 raw727))) (.add (.add (.mul jet3 jet616) (.mul jet56 jet69)) (.add (.mul jet38 jet600) (.mul jet69 jet56))))) (.add (.add (.add (.mul (.x 2) raw730) (.mul jet91 jet4)) (.add (.mul jet92 jet82) (.mul jet4 jet91))) (.add (.add (.mul jet35 jet565) (.mul jet81 jet68)) (.add (.mul jet44 jet601) (.mul jet68 jet81))))))
def raw732 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.add (.mul (.x 0) jet709) (.mul jet710 jet2)) (.add (.mul jet249 jet143) (.mul jet2 jet710))) (.add (.add (.mul jet21 jet564) (.mul jet54 jet63)) (.add (.mul jet23 jet583) (.mul jet63 jet54)))) (.add (.add (.add (.mul (.x 7) jet711) (.mul jet204 jet3)) (.add (.mul jet206 jet69) (.mul jet3 jet204))) (.add (.add (.mul jet20 jet601) (.mul jet68 jet27)) (.add (.mul jet35 jet587) (.mul jet27 jet68)))))) (.scale w2 (.add (.add (.add (.add (.mul (.x 1) jet712) (.mul jet713 jet19)) (.add (.mul jet215 jet129) (.mul jet19 jet713))) (.add (.add (.mul jet12 jet616) (.mul jet56 jet34)) (.add (.mul jet38 jet588) (.mul jet34 jet56)))) (.add (.add (.add (.mul (.x 6) jet714) (.mul jet715 jet5)) (.add (.mul jet214 jet131) (.mul jet5 jet715))) (.add (.add (.mul jet9 jet570) (.mul jet80 jet62)) (.add (.mul jet40 jet589) (.mul jet62 jet80))))))) (.scale w0 (.add (.add (.add (.add (.mul (.x 7) jet716) (.mul jet137 jet3)) (.add (.mul jet138 jet69) (.mul jet3 jet137))) (.add (.add (.mul jet13 jet601) (.mul jet68 jet18)) (.add (.mul jet35 jet590) (.mul jet18 jet68)))) (.add (.add (.add (.mul (.x 8) jet709) (.mul jet710 jet7)) (.add (.mul jet249 jet115) (.mul jet7 jet710))) (.add (.add (.mul jet21 jet563) (.mul jet67 jet63)) (.add (.mul jet14 jet583) (.mul jet63 jet67))))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.add (.add (.mul (.x 0) raw717) (.mul raw718 jet2)) (.add (.mul jet236 jet143) (.mul jet2 raw718))) (.add (.add (.mul jet28 jet564) (.mul jet54 jet130)) (.add (.mul jet23 jet592) (.mul jet130 jet54)))) (.add (.add (.add (.mul (.x 4) raw719) (.mul jet207 jet28)) (.add (.mul jet208 jet130) (.mul jet28 jet207))) (.add (.add (.mul jet2 jet569) (.mul jet53 jet143)) (.add (.mul jet29 jet593) (.mul jet143 jet53)))))) (.scale w2 (.add (.add (.add (.add (.mul (.x 1) raw721) (.mul raw722 jet19)) (.add (.mul jet238 jet129) (.mul jet19 raw722))) (.add (.add (.mul jet6 jet616) (.mul jet56 jet58)) (.add (.mul jet38 jet594) (.mul jet58 jet56)))) (.add (.add (.add (.mul (.x 3) raw723) (.mul raw724 jet6)) (.add (.mul jet234 jet58) (.mul jet6 raw724))) (.add (.add (.mul jet19 jet596) (.mul jet55 jet129)) (.add (.mul jet41 jet595) (.mul jet129 jet55))))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 4) raw725) (.mul jet139 jet28)) (.add (.mul jet140 jet130) (.mul jet28 jet139))) (.add (.add (.mul jet7 jet569) (.mul jet53 jet115)) (.add (.mul jet29 jet599) (.mul jet115 jet53)))) (.add (.add (.add (.mul (.x 8) raw717) (.mul raw718 jet7)) (.add (.mul jet236 jet115) (.mul jet7 raw718))) (.add (.add (.mul jet28 jet563) (.mul jet67 jet130)) (.add (.mul jet14 jet592) (.mul jet130 jet67))))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 5) raw726) (.mul raw727 jet1)) (.add (.mul jet237 jet128) (.mul jet1 raw727))) (.add (.add (.mul jet3 jet576) (.mul jet57 jet69)) (.add (.mul jet39 jet600) (.mul jet69 jet57)))) (.add (.add (.add (.mul (.x 7) raw728) (.mul raw729 jet3)) (.add (.mul jet244 jet69) (.mul jet3 raw729))) (.add (.add (.mul jet1 jet601) (.mul jet68 jet128)) (.add (.mul jet35 jet578) (.mul jet128 jet68))))))))) (.scale negOne raw731)))
def data732 : Step.Table :=
  [(3,[(66,coef5746),(192,coef5747),(4161,coef5748),(8256,coef5749),(262146,coef5750),
     (262272,coef5751),(266241,coef5752),(270336,coef5753),(524352,coef5754),(786432,coef4973),
     (16777281,coef5755),(16781376,coef5756),(17039361,coef5757),(17043456,coef5758),(33554496,coef5759),
     (33816576,coef5760),(1073741889,coef5761),(1073745984,coef5762),(1074003969,coef5763),(1074008064,coef5764),
     (1090519104,coef5765),(1090781184,coef5766),(2147483712,coef5767),(2147745792,coef5768),(68719476801,coef5769),
     (68719480896,coef5770),(68719738881,coef5771),(68719742976,coef5772),(68736254016,coef5773),(68736516096,coef5774),
     (69793218624,coef5775),(69793480704,coef5776),(137438953536,coef5777),(137439215616,coef5778)])]

theorem batch25 :
    (((raw717.verify data717 &&
    raw718.verify data718) &&
    (raw719.verify data719 &&
    (raw721.verify data721 &&
    raw722.verify data722))) &&
    ((raw723.verify data723 &&
    raw724.verify data724) &&
    (raw728.verify data728 &&
    (raw729.verify data729 &&
    raw732.verify data732)))) = true := by
  decide +kernel

def jet717 : Step := raw717.supply data717 (Step.lhs (Step.lhs (Step.lhs batch25)))
def jet718 : Step := raw718.supply data718 (Step.rhs (Step.lhs (Step.lhs batch25)))
def jet719 : Step := raw719.supply data719 (Step.lhs (Step.rhs (Step.lhs batch25)))
def jet721 : Step := raw721.supply data721 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch25))))
def jet722 : Step := raw722.supply data722 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch25))))
def jet723 : Step := raw723.supply data723 (Step.lhs (Step.lhs (Step.rhs batch25)))
def jet724 : Step := raw724.supply data724 (Step.rhs (Step.lhs (Step.rhs batch25)))
def jet728 : Step := raw728.supply data728 (Step.lhs (Step.rhs (Step.rhs batch25)))
def jet729 : Step := raw729.supply data729 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch25))))
def jet732 : Step := raw732.supply data732 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch25))))

end
end Ericksen.AppendixJ.Contact
