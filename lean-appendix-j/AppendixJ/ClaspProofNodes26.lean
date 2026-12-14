import AppendixJ.ClaspProofNodes25

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw733 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet569) (.mul jet53 jet2)) (.add (.mul jet29 jet143) (.mul jet2 jet53))) (.add (.add (.mul (.x 4) jet564) (.mul jet54 jet28)) (.add (.mul jet23 jet130) (.mul jet28 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet596) (.mul jet55 jet19)) (.add (.mul jet41 jet129) (.mul jet19 jet55))) (.add (.add (.mul (.x 3) jet616) (.mul jet56 jet6)) (.add (.mul jet38 jet58) (.mul jet6 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet576) (.mul jet57 jet6)) (.add (.mul jet39 jet58) (.mul jet6 jet57))) (.add (.add (.mul (.x 5) jet596) (.mul jet55 jet1)) (.add (.mul jet41 jet128) (.mul jet1 jet55)))))) (.add (.scale w1 jet708) (.scale w1 jet621))))
def raw734 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet53) (.mul jet29 jet2)) (.add (.mul (.x 4) jet54) (.mul jet23 jet28)))) (.scale w1 (.add (.add (.mul (.x 1) jet55) (.mul jet41 jet19)) (.add (.mul (.x 3) jet56) (.mul jet38 jet6))))) (.scale w0 (.add (.add (.mul (.x 3) jet57) (.mul jet39 jet6)) (.add (.mul (.x 5) jet55) (.mul jet41 jet1))))) (.add (.scale w1 jet200) (.scale w1 jet72))))
def raw735 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.add (.mul (.x 0) jet563) (.mul jet67 jet2)) (.add (.mul jet14 jet143) (.mul jet2 jet67))) (.add (.add (.mul (.x 8) jet564) (.mul jet54 jet7)) (.add (.mul jet23 jet115) (.mul jet7 jet54))))) (.scale w13 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53))) (.add (.add (.mul (.x 4) jet565) (.mul jet81 jet28)) (.add (.mul jet44 jet130) (.mul jet28 jet81)))))) (.scale w14 (.add (.add (.add (.mul (.x 2) jet570) (.mul jet80 jet4)) (.add (.mul jet40 jet82) (.mul jet4 jet80))) (.add (.add (.mul (.x 6) jet565) (.mul jet81 jet5)) (.add (.mul jet44 jet131) (.mul jet5 jet81)))))) (.scale w15 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet576) (.mul jet57 jet1)) (.add (.mul jet39 jet128) (.mul jet1 jet57))) (.add (.add (.mul (.x 5) jet576) (.mul jet57 jet1)) (.add (.mul jet39 jet128) (.mul jet1 jet57)))))) (.scale w16 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.zero)))
def raw736 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet67) (.mul jet14 jet2)) (.add (.mul (.x 8) jet54) (.mul jet23 jet7)))) (.scale w13 (.add (.add (.mul (.x 2) jet81) (.mul jet44 jet4)) (.add (.mul (.x 2) jet81) (.mul jet44 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet53) (.mul jet29 jet4)) (.add (.mul (.x 4) jet81) (.mul jet44 jet28))))) (.scale w14 (.add (.add (.mul (.x 2) jet80) (.mul jet40 jet4)) (.add (.mul (.x 6) jet81) (.mul jet44 jet5))))) (.scale w15 (.add (.add (.mul (.x 4) jet53) (.mul jet29 jet28)) (.add (.mul (.x 4) jet53) (.mul jet29 jet28))))) (.scale w1 (.add (.add (.mul (.x 5) jet57) (.mul jet39 jet1)) (.add (.mul (.x 5) jet57) (.mul jet39 jet1))))) (.scale w16 (.add (.add (.mul (.x 6) jet80) (.mul jet40 jet5)) (.add (.mul (.x 6) jet80) (.mul jet40 jet5))))) (.zero)))
def raw737 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.mul (.x 0) jet563) (.mul jet67 jet2)) (.add (.mul jet14 jet143) (.mul jet2 jet67))) (.add (.add (.mul (.x 8) jet564) (.mul jet54 jet7)) (.add (.mul jet23 jet115) (.mul jet7 jet54))))) (.scale w34 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w35 (.add (.add (.add (.mul (.x 2) jet570) (.mul jet80 jet4)) (.add (.mul jet40 jet82) (.mul jet4 jet80))) (.add (.add (.mul (.x 6) jet565) (.mul jet81 jet5)) (.add (.mul jet44 jet131) (.mul jet5 jet81)))))) (.scale w2 (.add (.add (.add (.mul (.x 3) jet596) (.mul jet55 jet6)) (.add (.mul jet41 jet58) (.mul jet6 jet55))) (.add (.add (.mul (.x 3) jet596) (.mul jet55 jet6)) (.add (.mul jet41 jet58) (.mul jet6 jet55)))))) (.scale w36 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet570) (.mul jet80 jet28)) (.add (.mul jet40 jet130) (.mul jet28 jet80))) (.add (.add (.mul (.x 6) jet569) (.mul jet53 jet5)) (.add (.mul jet29 jet131) (.mul jet5 jet53)))))) (.scale w37 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.zero)))
def raw738 : Step := (.save (.add (.add (.add (.add (.add (.mul (.x 0) raw733) (.mul raw734 jet2)) (.add (.mul jet212 jet143) (.mul jet2 raw734))) (.add (.add (.mul jet22 jet564) (.mul jet54 jet51)) (.add (.mul jet23 jet591) (.mul jet51 jet54)))) (.add (.add (.add (.mul (.x 1) jet721) (.mul jet722 jet19)) (.add (.mul jet238 jet129) (.mul jet19 jet722))) (.add (.add (.mul jet6 jet616) (.mul jet56 jet58)) (.add (.mul jet38 jet594) (.mul jet58 jet56))))) (.add (.add (.add (.mul (.x 2) raw737) (.mul jet126 jet4)) (.add (.mul jet127 jet82) (.mul jet4 jet126))) (.add (.add (.mul jet41 jet565) (.mul jet81 jet55)) (.add (.mul jet44 jet596) (.mul jet55 jet81))))))
def raw739 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.add (.mul (.x 0) jet709) (.mul jet710 jet2)) (.add (.mul jet249 jet143) (.mul jet2 jet710))) (.add (.add (.mul jet21 jet564) (.mul jet54 jet63)) (.add (.mul jet23 jet583) (.mul jet63 jet54)))) (.add (.add (.add (.mul (.x 7) jet711) (.mul jet204 jet3)) (.add (.mul jet206 jet69) (.mul jet3 jet204))) (.add (.add (.mul jet20 jet601) (.mul jet68 jet27)) (.add (.mul jet35 jet587) (.mul jet27 jet68)))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 1) jet712) (.mul jet713 jet19)) (.add (.mul jet215 jet129) (.mul jet19 jet713))) (.add (.add (.mul jet12 jet616) (.mul jet56 jet34)) (.add (.mul jet38 jet588) (.mul jet34 jet56)))) (.add (.add (.add (.mul (.x 6) jet714) (.mul jet715 jet5)) (.add (.mul jet214 jet131) (.mul jet5 jet715))) (.add (.add (.mul jet9 jet570) (.mul jet80 jet62)) (.add (.mul jet40 jet589) (.mul jet62 jet80))))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 3) jet716) (.mul jet137 jet6)) (.add (.mul jet138 jet58) (.mul jet6 jet137))) (.add (.add (.mul jet13 jet596) (.mul jet55 jet18)) (.add (.mul jet41 jet590) (.mul jet18 jet55)))) (.add (.add (.add (.mul (.x 8) raw733) (.mul raw734 jet7)) (.add (.mul jet212 jet115) (.mul jet7 raw734))) (.add (.add (.mul jet22 jet563) (.mul jet67 jet51)) (.add (.mul jet14 jet591) (.mul jet51 jet67))))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 5) jet712) (.mul jet713 jet1)) (.add (.mul jet215 jet128) (.mul jet1 jet713))) (.add (.add (.mul jet12 jet576) (.mul jet57 jet34)) (.add (.mul jet39 jet588) (.mul jet34 jet57)))) (.add (.add (.add (.mul (.x 6) raw735) (.mul raw736 jet5)) (.add (.mul jet233 jet131) (.mul jet5 raw736))) (.add (.add (.mul jet8 jet570) (.mul jet80 jet61)) (.add (.mul jet40 jet577) (.mul jet61 jet80))))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.add (.add (.mul (.x 0) jet717) (.mul jet718 jet2)) (.add (.mul jet236 jet143) (.mul jet2 jet718))) (.add (.add (.mul jet28 jet564) (.mul jet54 jet130)) (.add (.mul jet23 jet592) (.mul jet130 jet54)))) (.add (.add (.add (.mul (.x 4) jet719) (.mul jet207 jet28)) (.add (.mul jet208 jet130) (.mul jet28 jet207))) (.add (.add (.mul jet2 jet569) (.mul jet53 jet143)) (.add (.mul jet29 jet593) (.mul jet143 jet53)))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 1) jet721) (.mul jet722 jet19)) (.add (.mul jet238 jet129) (.mul jet19 jet722))) (.add (.add (.mul jet6 jet616) (.mul jet56 jet58)) (.add (.mul jet38 jet594) (.mul jet58 jet56)))) (.add (.add (.add (.mul (.x 3) jet723) (.mul jet724 jet6)) (.add (.mul jet234 jet58) (.mul jet6 jet724))) (.add (.add (.mul jet19 jet596) (.mul jet55 jet129)) (.add (.mul jet41 jet595) (.mul jet129 jet55))))))) (.scale w0 (.add (.add (.add (.add (.mul (.x 3) jet728) (.mul jet729 jet6)) (.add (.mul jet244 jet58) (.mul jet6 jet729))) (.add (.add (.mul jet1 jet596) (.mul jet55 jet128)) (.add (.mul jet41 jet578) (.mul jet128 jet55)))) (.add (.add (.add (.mul (.x 5) jet721) (.mul jet722 jet1)) (.add (.mul jet238 jet128) (.mul jet1 jet722))) (.add (.add (.mul jet6 jet576) (.mul jet57 jet58)) (.add (.mul jet39 jet594) (.mul jet58 jet57))))))))) (.scale negOne raw738)))
def raw740 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add jet622 (.scale w47 (.wrap jet658))) (.scale w72 (.wrap jet679))) (.scale w47 (.wrap jet690))) (.wrap jet701)) (.scale w47 jet707)) (.wrap jet732)) (.wrap raw739)))
def data740 : Step.Table :=
  [(3,[(66,coef5779),(192,coef5780),(4161,coef5781),(8256,coef5782),(262272,coef2322),
     (266241,coef5783),(270336,coef5784),(524352,coef1177),(16777281,coef5785),(16781376,coef5786),
     (17039361,coef5783),(17043456,coef5787),(33554496,coef5788),(33816576,coef5789),(1073741889,coef5790),
     (1073745984,coef5791),(1074003969,coef5792),(1074008064,coef5793),(1090519104,coef5794),(1090781184,coef5795),
     (2147483712,coef5796),(2147745792,coef5797),(68719476801,coef5798),(68719480896,coef5799),(68719738881,coef5800),
     (68719742976,coef5801),(68736254016,coef5802),(68736516096,coef4343),(69793218624,coef5803),(69793480704,coef4345)])]
def raw741 : Step := (.save (.add (.zero) (.scale w1 jet305)))
def data741 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef2695),(4160,coef2696),(262145,coef2697),(266240,coef2698),(16777280,coef2699),
     (17039360,coef822),(1074003968,coef723)])]
def raw742 : Step := (.save (.add (.zero) (.scale w1 jet300)))
def data742 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef2616),(4160,coef2617),(262145,coef2618),(266240,coef770),(16777280,coef2619),
     (17039360,coef318),(1073741888,coef2620),(1074003968,coef1124),(68719476800,coef2621)])]
def raw743 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet127) (.mul jet41 jet44)) (.add (.mul (.x 3) jet94) (.mul jet44 jet41)))) (.scale w24 (.add (.add (.mul (.x 2) jet92) (.mul jet35 jet44)) (.add (.mul (.x 7) jet94) (.mul jet44 jet35))))) (.zero)))
def data743 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[])]
def raw744 : Step := (.save (.add (.add (.scale w38 (.add (.add (.mul (.x 3) jet125) (.mul jet40 jet41)) (.add (.mul (.x 6) jet127) (.mul jet41 jet40)))) (.scale w24 (.add (.add (.mul (.x 4) jet92) (.mul jet35 jet29)) (.add (.mul (.x 7) jet257) (.mul jet29 jet35))))) (.scale w50 (.wrap jet230))))
def data744 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef5804),(128,coef5805),(4097,coef5806),(8192,coef5807),(262208,coef5808),
     (524288,coef670),(16777217,coef5809),(16781312,coef5810),(33554432,coef5811),(1073741825,coef5812),
     (1073745920,coef5813),(1090519040,coef5814),(2147483648,coef5815)]),
   (3,[(66,coef5816),(192,coef5817),(4161,coef5818),(8256,coef5819),(262146,coef5820),
     (262272,coef5821),(266241,coef5822),(270336,coef5823),(524352,coef501),(786432,coef5824),
     (16777281,coef5825),(16781376,coef5826),(17039361,coef5827),(17043456,coef5828),(33554496,coef5829),
     (33816576,coef5830),(1073741889,coef5831),(1073745984,coef5832),(1074003969,coef5833),(1074008064,coef5834),
     (1090519104,coef5835),(1090781184,coef5836),(2147483712,coef5837),(2147745792,coef5838),(68719476801,coef5839),
     (68719480896,coef5840),(68719738881,coef5841),(68719742976,coef302),(68736254016,coef5842),(68736516096,coef5843),
     (69793218624,coef5844),(69793480704,coef5845),(137438953536,coef5846)])]
def raw745 : Step := (.save (.add (.zero) (.scale w1 (.wrap jet230))))
def data745 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef2023),(128,coef2024),(4097,coef2025),(8192,coef2026),(262208,coef2027),
     (524288,coef1460),(16777217,coef2028),(16781312,coef2029),(33554432,coef2030),(1073741825,coef2031),
     (1073745920,coef2032),(1090519040,coef2033),(2147483648,coef2034)]),
   (3,[(66,coef2035),(192,coef2036),(4161,coef2037),(8256,coef2038),(262146,coef2039),
     (262272,coef2040),(266241,coef2041),(270336,coef2042),(524352,coef2043),(786432,coef898),
     (16777281,coef2044),(16781376,coef2045),(17039361,coef2046),(17043456,coef2047),(33554496,coef2048),
     (33816576,coef2049),(1073741889,coef2050),(1073745984,coef2051),(1074003969,coef2052),(1074008064,coef2053),
     (1090519104,coef2054),(1090781184,coef2055),(2147483712,coef2056),(2147745792,coef2057),(68719476801,coef2058),
     (68719480896,coef2059),(68719738881,coef2060),(68719742976,coef839),(68736254016,coef2061),(68736516096,coef2062),
     (69793218624,coef2063),(69793480704,coef2064),(137438953536,coef2065)])]
def raw746 : Step := (.save (.add (.zero) (.scale w1 jet418)))
def data746 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef3179),(4160,coef3209),(262145,coef1275),(266240,coef615),(16777280,coef3210),
     (17039360,coef2027),(1073741888,coef3211),(1074003968,coef836)])]
def raw747 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet136) (.mul jet14 jet23)) (.add (.mul (.x 8) jet90) (.mul jet23 jet14)))) (.scale w13 (.add (.add (.mul (.x 2) jet94) (.mul jet44 jet44)) (.add (.mul (.x 2) jet94) (.mul jet44 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) jet257) (.mul jet29 jet44)) (.add (.mul (.x 4) jet94) (.mul jet44 jet29))))) (.scale w14 (.add (.add (.mul (.x 2) jet125) (.mul jet40 jet44)) (.add (.mul (.x 6) jet94) (.mul jet44 jet40))))) (.scale w15 (.add (.add (.mul (.x 4) jet257) (.mul jet29 jet29)) (.add (.mul (.x 4) jet257) (.mul jet29 jet29))))) (.scale w1 (.add (.add (.mul (.x 5) jet79) (.mul jet39 jet39)) (.add (.mul (.x 5) jet79) (.mul jet39 jet39))))) (.scale w16 (.add (.add (.mul (.x 6) jet125) (.mul jet40 jet40)) (.add (.mul (.x 6) jet125) (.mul jet40 jet40))))) (.zero)))
def data747 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef677),(128,coef5847),(4097,coef2732),(8192,coef2733),(262208,coef2734),
     (524288,coef1275),(16777217,coef2735),(16781312,coef2736),(33554432,coef2737),(1073741825,coef305),
     (1073745920,coef2738),(1090519040,coef2739),(2147483648,coef1771)]),
   (3,[(66,coef5848),(192,coef5849),(4161,coef5850),(8256,coef5851),(262146,coef5852),
     (262272,coef5853),(266241,coef5854),(270336,coef2746),(524352,coef5855),(16777281,coef5856),
     (16781376,coef5857),(17039361,coef5858),(17043456,coef5859),(33554496,coef5860),(33816576,coef5861),
     (1073741889,coef5862),(1073745984,coef5863),(1074003969,coef5864),(1074008064,coef5865),(1090519104,coef5866),
     (1090781184,coef5867),(2147483712,coef5868),(2147745792,coef5869),(68719476801,coef5870),(68719480896,coef5871),
     (68719738881,coef2764),(68719742976,coef2765),(68736254016,coef5872),(68736516096,coef2767),(69793218624,coef5873),
     (69793480704,coef2769),(137438953536,coef5874)])]
def raw748 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet136) (.mul jet14 jet38)) (.add (.mul (.x 8) jet203) (.mul jet38 jet14)))) (.scale w2 (.add (.add (.mul (.x 2) jet127) (.mul jet41 jet44)) (.add (.mul (.x 3) jet94) (.mul jet44 jet41))))) (.scale w3 (.add (.add (.mul (.x 3) jet125) (.mul jet40 jet41)) (.add (.mul (.x 6) jet127) (.mul jet41 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet136) (.mul jet14 jet39)) (.add (.mul (.x 8) jet79) (.mul jet39 jet14))))) (.scale w44 (.wrap jet230))))
def data748 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef5875),(4097,coef2475),(8192,coef2476),(262208,coef614),
     (524288,coef615),(16777217,coef2477),(16781312,coef2478),(33554432,coef2479),(1073741825,coef793),
     (1073745920,coef2480),(1090519040,coef2481),(2147483648,coef2482)]),
   (3,[(66,coef5876),(192,coef5877),(4161,coef5878),(8256,coef5879),(262146,coef627),
     (262272,coef5880),(266241,coef2488),(270336,coef2489),(524352,coef5881),(786432,coef632),
     (16777281,coef5882),(16781376,coef5883),(17039361,coef5884),(17043456,coef5885),(33554496,coef5886),
     (33816576,coef5887),(1073741889,coef5888),(1073745984,coef5889),(1074003969,coef5890),(1074008064,coef2500),
     (1090519104,coef5891),(1090781184,coef5892),(2147483712,coef5893),(2147745792,coef5894),(68719476801,coef5895),
     (68719480896,coef5896),(68719738881,coef2507),(68719742976,coef2508),(68736254016,coef5897),(68736516096,coef2510),
     (69793218624,coef5898),(69793480704,coef2512),(137438953536,coef5899)])]
def raw749 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw747) (.mul jet233 jet41)) (.add (.mul jet8 jet127) (.mul jet41 jet233))) (.add (.add (.mul (.x 4) raw748) (.mul jet244 jet29)) (.add (.mul jet1 jet257) (.mul jet29 jet244)))) (.add (.add (.mul (.x 5) raw746) (.mul jet79 jet39)) (.add (.mul jet39 jet79) (.mul jet39 jet79)))))
def raw750 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.add (.mul (.x 0) raw741) (.mul jet136 jet23)) (.add (.mul jet14 jet90) (.mul jet23 jet136))) (.add (.add (.mul (.x 8) raw742) (.mul jet90 jet14)) (.add (.mul jet23 jet136) (.mul jet14 jet90))))) (.scale w13 (.add (.add (.add (.mul (.x 2) raw743) (.mul jet94 jet44)) (.add (.mul jet44 jet94) (.mul jet44 jet94))) (.add (.add (.mul (.x 2) raw743) (.mul jet94 jet44)) (.add (.mul jet44 jet94) (.mul jet44 jet94)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) raw744) (.mul jet257 jet44)) (.add (.mul jet29 jet94) (.mul jet44 jet257))) (.add (.add (.mul (.x 4) raw743) (.mul jet94 jet29)) (.add (.mul jet44 jet257) (.mul jet29 jet94)))))) (.scale w14 (.add (.add (.add (.mul (.x 2) raw745) (.mul jet125 jet44)) (.add (.mul jet40 jet94) (.mul jet44 jet125))) (.add (.add (.mul (.x 6) raw743) (.mul jet94 jet40)) (.add (.mul jet44 jet125) (.mul jet40 jet94)))))) (.scale w15 (.add (.add (.add (.mul (.x 4) raw744) (.mul jet257 jet29)) (.add (.mul jet29 jet257) (.mul jet29 jet257))) (.add (.add (.mul (.x 4) raw744) (.mul jet257 jet29)) (.add (.mul jet29 jet257) (.mul jet29 jet257)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw746) (.mul jet79 jet39)) (.add (.mul jet39 jet79) (.mul jet39 jet79))) (.add (.add (.mul (.x 5) raw746) (.mul jet79 jet39)) (.add (.mul jet39 jet79) (.mul jet39 jet79)))))) (.scale w16 (.add (.add (.add (.mul (.x 6) raw745) (.mul jet125 jet40)) (.add (.mul jet40 jet125) (.mul jet40 jet125))) (.add (.add (.mul (.x 6) raw745) (.mul jet125 jet40)) (.add (.mul jet40 jet125) (.mul jet40 jet125)))))))) (.scale negOne raw749)))
def raw751 : Step := (.wrap (.scale w47 raw750))
def data751 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef5900),(4160,coef5901),(262145,coef5141),(266240,coef5902),(16777280,coef5903),
     (17039360,coef2027),(1074003968,coef836)])]

theorem batch26 :
    (((raw740.verify data740 &&
    raw741.verify data741) &&
    (raw742.verify data742 &&
    (raw743.verify data743 &&
    raw744.verify data744))) &&
    ((raw745.verify data745 &&
    raw746.verify data746) &&
    (raw747.verify data747 &&
    (raw748.verify data748 &&
    raw751.verify data751)))) = true := by
  decide +kernel

def jet740 : Step := raw740.supply data740 (Step.lhs (Step.lhs (Step.lhs batch26)))
def jet741 : Step := raw741.supply data741 (Step.rhs (Step.lhs (Step.lhs batch26)))
def jet742 : Step := raw742.supply data742 (Step.lhs (Step.rhs (Step.lhs batch26)))
def jet743 : Step := raw743.supply data743 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch26))))
def jet744 : Step := raw744.supply data744 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch26))))
def jet745 : Step := raw745.supply data745 (Step.lhs (Step.lhs (Step.rhs batch26)))
def jet746 : Step := raw746.supply data746 (Step.rhs (Step.lhs (Step.rhs batch26)))
def jet747 : Step := raw747.supply data747 (Step.lhs (Step.rhs (Step.rhs batch26)))
def jet748 : Step := raw748.supply data748 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch26))))
def jet751 : Step := raw751.supply data751 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch26))))

end
end Ericksen.AppendixJ.Contact
