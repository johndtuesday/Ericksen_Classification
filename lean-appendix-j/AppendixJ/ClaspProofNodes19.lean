import AppendixJ.ClaspProofNodes18

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw622 : Step := (.wrap (.add (.add (.add (.add (.mul (.x 6) jet581) (.mul jet429 jet5)) (.add (.mul jet97 jet131) (.mul jet5 jet429))) (.add (.add (.mul (.x 7) jet613) (.mul jet575 jet3)) (.add (.mul jet50 jet69) (.mul jet3 jet575)))) (.add (.add (.mul (.x 8) jet621) (.mul jet72 jet7)) (.add (.mul jet78 jet115) (.mul jet7 jet72)))))
def data622 : Step.Table :=
  [(3,[(66,coef4822),(192,coef4823),(4161,coef4824),(8256,coef4825),(262146,coef4826),
     (262272,coef4827),(266241,coef4828),(270336,coef4829),(524352,coef4830),(16777281,coef4831),
     (16781376,coef4832),(17039361,coef4833),(17043456,coef4834),(33554496,coef4835),(33816576,coef4836),
     (1073741889,coef4837),(1073745984,coef4838),(1074003969,coef4839),(1074008064,coef4840),(1090519104,coef4841),
     (1090781184,coef4842),(2147483712,coef4843),(2147745792,coef1543),(68719476801,coef1643),(68719480896,coef4844),
     (68736254016,coef4845),(69793218624,coef4846)])]
def raw623 : Step := (.save (.add (.add (.add (.add (.scale w22 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w22 (.add (.add (.mul (.x 1) jet69) (.mul jet3 jet19)) (.add (.mul (.x 7) jet129) (.mul jet19 jet3))))) (.scale w0 (.add (.add (.mul (.x 2) jet115) (.mul jet7 jet4)) (.add (.mul (.x 8) jet82) (.mul jet4 jet7))))) (.scale w23 (.add (.add (.mul (.x 5) jet69) (.mul jet3 jet1)) (.add (.mul (.x 7) jet128) (.mul jet1 jet3))))) (.scale w48 jet582)))
def data623 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4847),(16777216,coef4847)]),
   (2,[(65,coef4848),(4160,coef4849),(262145,coef4850),(266240,coef4851),(16777280,coef4852),
     (17039360,coef4853),(1073741888,coef4854),(1074003968,coef4686),(68719476800,coef728)])]
def raw624 : Step := (.save (.add (.add (.add (.add (.scale w25 (.add (.add (.mul (.x 0) jet130) (.mul jet28 jet2)) (.add (.mul (.x 4) jet143) (.mul jet2 jet28)))) (.scale w24 (.add (.add (.mul (.x 0) jet131) (.mul jet5 jet2)) (.add (.mul (.x 6) jet143) (.mul jet2 jet5))))) (.scale w25 (.add (.add (.mul (.x 1) jet69) (.mul jet3 jet19)) (.add (.mul (.x 7) jet129) (.mul jet19 jet3))))) (.scale w26 (.add (.add (.mul (.x 5) jet69) (.mul jet3 jet1)) (.add (.mul (.x 7) jet128) (.mul jet1 jet3))))) (.scale w49 jet582)))
def data624 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4855),(16777216,coef4855),(1073741824,coef4856)]),
   (2,[(65,coef734),(4160,coef4857),(262145,coef4327),(266240,coef4858),(16777280,coef4859),
     (17039360,coef4860),(1073741888,coef725),(1074003968,coef4861),(68719476800,coef1295)])]
def raw625 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet590) (.mul jet18 jet2)) (.add (.mul jet13 jet143) (.mul jet2 jet18))) (.add (.add (.mul (.x 1) jet599) (.mul jet115 jet19)) (.add (.mul jet7 jet129) (.mul jet19 jet115)))) (.add (.add (.mul (.x 2) jet563) (.mul jet67 jet4)) (.add (.mul jet14 jet82) (.mul jet4 jet67)))))
def raw626 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet577) (.mul jet61 jet19)) (.add (.mul jet8 jet129) (.mul jet19 jet61))) (.add (.add (.mul (.x 5) jet589) (.mul jet62 jet1)) (.add (.mul jet9 jet128) (.mul jet1 jet62))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33))) (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet615) (.mul jet52 jet4)) (.add (.mul jet11 jet82) (.mul jet4 jet52))) (.add (.add (.mul (.x 4) jet614) (.mul jet33 jet28)) (.add (.mul jet10 jet130) (.mul jet28 jet33)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet588) (.mul jet34 jet4)) (.add (.mul jet12 jet82) (.mul jet4 jet34))) (.add (.add (.mul (.x 6) jet614) (.mul jet33 jet5)) (.add (.mul jet10 jet131) (.mul jet5 jet33)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52))) (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34))) (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet590) (.mul jet18 jet7)) (.add (.mul jet13 jet115) (.mul jet7 jet18))) (.add (.add (.mul (.x 8) jet590) (.mul jet18 jet7)) (.add (.mul jet13 jet115) (.mul jet7 jet18)))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet578) (.mul jet128 jet2)) (.add (.mul jet1 jet143) (.mul jet2 jet128))) (.add (.add (.mul (.x 5) jet593) (.mul jet143 jet1)) (.add (.mul jet2 jet128) (.mul jet1 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet600) (.mul jet69 jet4)) (.add (.mul jet3 jet82) (.mul jet4 jet69))) (.add (.add (.mul (.x 7) raw623) (.mul jet82 jet3)) (.add (.mul jet4 jet69) (.mul jet3 jet82)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw624) (.mul jet131 jet6)) (.add (.mul jet5 jet58) (.mul jet6 jet131))) (.add (.add (.mul (.x 6) jet594) (.mul jet58 jet5)) (.add (.mul jet6 jet131) (.mul jet5 jet58)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet599) (.mul jet115 jet1)) (.add (.mul jet7 jet128) (.mul jet1 jet115))) (.add (.add (.mul (.x 8) jet578) (.mul jet128 jet7)) (.add (.mul jet1 jet115) (.mul jet7 jet128)))))))) (.scale negOne raw625)))
def raw627 : Step := (.save (.scale w55 raw626))
def data627 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4856)]),
   (2,[(128,coef4862),(4097,coef4863),(8192,coef4864),(16777217,coef4863),(16781312,coef4865),
     (33554432,coef4866),(1073741825,coef4867),(1073745920,coef4868),(1090519040,coef4869),(2147483648,coef4327)]),
   (3,[(66,coef4870),(192,coef4871),(4161,coef4872),(8256,coef4873),(262146,coef4874),
     (262272,coef4875),(266241,coef4876),(270336,coef4877),(524352,coef4191),(16777281,coef4878),
     (16781376,coef4879),(17039361,coef4711),(17043456,coef4880),(33554496,coef4881),(33816576,coef4882),
     (1073741889,coef4883),(1073745984,coef4884),(1074003969,coef4885),(1074008064,coef4886),(1090519104,coef4887),
     (1090781184,coef4888),(2147483712,coef4889),(2147745792,coef4890),(68719476801,coef4499),(68719480896,coef4891),
     (68719738881,coef4892),(68719742976,coef4893),(68736254016,coef4894),(68736516096,coef4895),(69793218624,coef4896),
     (69793480704,coef4897),(137438953536,coef4898)])]
def raw628 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet578) (.mul jet128 jet2)) (.add (.mul jet1 jet143) (.mul jet2 jet128))) (.add (.add (.mul (.x 5) jet593) (.mul jet143 jet1)) (.add (.mul jet2 jet128) (.mul jet1 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet600) (.mul jet69 jet4)) (.add (.mul jet3 jet82) (.mul jet4 jet69))) (.add (.add (.mul (.x 7) raw623) (.mul jet82 jet3)) (.add (.mul jet4 jet69) (.mul jet3 jet82)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw624) (.mul jet131 jet6)) (.add (.mul jet5 jet58) (.mul jet6 jet131))) (.add (.add (.mul (.x 6) jet594) (.mul jet58 jet5)) (.add (.mul jet6 jet131) (.mul jet5 jet58)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet599) (.mul jet115 jet1)) (.add (.mul jet7 jet128) (.mul jet1 jet115))) (.add (.add (.mul (.x 8) jet578) (.mul jet128 jet7)) (.add (.mul jet1 jet115) (.mul jet7 jet128)))))) (.scale w44 raw627)))
def data628 : Step.Table :=
  [(0,[]),
   (1,[(64,coef4746)]),
   (3,[(66,coef4899),(192,coef4900),(4161,coef4901),(8256,coef4902),(262146,coef4903),
     (262272,coef4904),(266241,coef4905),(270336,coef4906),(524352,coef4907),(786432,coef1123),
     (16777281,coef4908),(16781376,coef4909),(17039361,coef4910),(17043456,coef4911),(33554496,coef4912),
     (33816576,coef4913),(1073741889,coef4914),(1073745984,coef4915),(1074003969,coef4916),(1074008064,coef4917),
     (1090519104,coef4918),(1090781184,coef4919),(2147483712,coef4920),(2147745792,coef4921),(68719476801,coef4585),
     (68719480896,coef4922),(68719738881,coef1427),(68719742976,coef4923),(68736254016,coef4924),(68736516096,coef4925),
     (69793218624,coef4926),(69793480704,coef4927),(137438953536,coef4928)])]
def raw629 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet587) (.mul jet27 jet2)) (.add (.mul jet20 jet143) (.mul jet2 jet27))) (.add (.add (.mul (.x 1) jet593) (.mul jet143 jet19)) (.add (.mul jet2 jet129) (.mul jet19 jet143)))) (.add (.add (.mul (.x 2) jet564) (.mul jet54 jet4)) (.add (.mul jet23 jet82) (.mul jet4 jet54)))))
def raw630 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet587) (.mul jet27 jet2)) (.add (.mul jet20 jet143) (.mul jet2 jet27))) (.add (.add (.mul (.x 0) jet587) (.mul jet27 jet2)) (.add (.mul jet20 jet143) (.mul jet2 jet27))))) (.scale w17 (.add (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33))) (.add (.add (.mul (.x 2) jet614) (.mul jet33 jet4)) (.add (.mul jet10 jet82) (.mul jet4 jet33)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet588) (.mul jet34 jet4)) (.add (.mul jet12 jet82) (.mul jet4 jet34))) (.add (.add (.mul (.x 6) jet614) (.mul jet33 jet5)) (.add (.mul jet10 jet131) (.mul jet5 jet33)))))) (.scale w18 (.add (.add (.add (.mul (.x 3) jet583) (.mul jet63 jet6)) (.add (.mul jet21 jet58) (.mul jet6 jet63))) (.add (.add (.mul (.x 7) jet591) (.mul jet51 jet3)) (.add (.mul jet22 jet69) (.mul jet3 jet51)))))) (.scale w19 (.add (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52))) (.add (.add (.mul (.x 4) jet615) (.mul jet52 jet28)) (.add (.mul jet11 jet130) (.mul jet28 jet52)))))) (.scale w20 (.add (.add (.add (.mul (.x 4) jet588) (.mul jet34 jet28)) (.add (.mul jet12 jet130) (.mul jet28 jet34))) (.add (.add (.mul (.x 6) jet615) (.mul jet52 jet5)) (.add (.mul jet11 jet131) (.mul jet5 jet52)))))) (.scale w21 (.add (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34))) (.add (.add (.mul (.x 6) jet588) (.mul jet34 jet5)) (.add (.mul jet12 jet131) (.mul jet5 jet34)))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet595) (.mul jet129 jet2)) (.add (.mul jet19 jet143) (.mul jet2 jet129))) (.add (.add (.mul (.x 1) jet593) (.mul jet143 jet19)) (.add (.mul jet2 jet129) (.mul jet19 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet578) (.mul jet128 jet2)) (.add (.mul jet1 jet143) (.mul jet2 jet128))) (.add (.add (.mul (.x 5) jet593) (.mul jet143 jet1)) (.add (.mul jet2 jet128) (.mul jet1 jet143)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet599) (.mul jet115 jet19)) (.add (.mul jet7 jet129) (.mul jet19 jet115))) (.add (.add (.mul (.x 8) jet595) (.mul jet129 jet7)) (.add (.mul jet19 jet115) (.mul jet7 jet129)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw624) (.mul jet131 jet6)) (.add (.mul jet5 jet58) (.mul jet6 jet131))) (.add (.add (.mul (.x 6) jet594) (.mul jet58 jet5)) (.add (.mul jet6 jet131) (.mul jet5 jet58)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet599) (.mul jet115 jet1)) (.add (.mul jet7 jet128) (.mul jet1 jet115))) (.add (.add (.mul (.x 8) jet578) (.mul jet128 jet7)) (.add (.mul jet1 jet115) (.mul jet7 jet128)))))))) (.scale negOne raw629)))
def raw631 : Step := (.save (.add (.scale w1 raw630) (.scale w47 raw626)))
def raw632 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet595) (.mul jet129 jet2)) (.add (.mul jet19 jet143) (.mul jet2 jet129))) (.add (.add (.mul (.x 1) jet593) (.mul jet143 jet19)) (.add (.mul jet2 jet129) (.mul jet19 jet143))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet578) (.mul jet128 jet2)) (.add (.mul jet1 jet143) (.mul jet2 jet128))) (.add (.add (.mul (.x 5) jet593) (.mul jet143 jet1)) (.add (.mul jet2 jet128) (.mul jet1 jet143)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet599) (.mul jet115 jet19)) (.add (.mul jet7 jet129) (.mul jet19 jet115))) (.add (.add (.mul (.x 8) jet595) (.mul jet129 jet7)) (.add (.mul jet19 jet115) (.mul jet7 jet129)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw624) (.mul jet131 jet6)) (.add (.mul jet5 jet58) (.mul jet6 jet131))) (.add (.add (.mul (.x 6) jet594) (.mul jet58 jet5)) (.add (.mul jet6 jet131) (.mul jet5 jet58)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet599) (.mul jet115 jet1)) (.add (.mul jet7 jet128) (.mul jet1 jet115))) (.add (.add (.mul (.x 8) jet578) (.mul jet128 jet7)) (.add (.mul jet1 jet115) (.mul jet7 jet128)))))) (.add (.scale w1 raw631) (.scale w44 raw627))))
def data632 : Step.Table :=
  [(0,[(0,coef4929)]),
   (1,[(262144,coef4930)]),
   (2,[(2,coef4931),(128,coef4932),(4097,coef4933),(8192,coef4934),(262208,coef4935),
     (524288,coef4645),(16777217,coef4936),(16781312,coef4937),(33554432,coef4938),(1073741825,coef4939),
     (1073745920,coef4940),(1090519040,coef4941),(2147483648,coef4942),(68719476737,coef4943),(68719480832,coef4944),
     (68736253952,coef4945),(69793218560,coef4946),(137438953472,coef4947)])]
def raw633 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 1) jet592) (.mul jet130 jet19)) (.add (.mul jet28 jet129) (.mul jet19 jet130)))) (.add (.add (.mul (.x 2) jet569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53)))))
def raw634 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 0) jet615) (.mul jet52 jet2)) (.add (.mul jet11 jet143) (.mul jet2 jet52))) (.add (.add (.mul (.x 4) jet587) (.mul jet27 jet28)) (.add (.mul jet20 jet130) (.mul jet28 jet27))))) (.scale w0 (.add (.add (.add (.mul (.x 4) jet590) (.mul jet18 jet28)) (.add (.mul jet13 jet130) (.mul jet28 jet18))) (.add (.add (.mul (.x 8) jet615) (.mul jet52 jet7)) (.add (.mul jet11 jet115) (.mul jet7 jet52)))))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet594) (.mul jet58 jet2)) (.add (.mul jet6 jet143) (.mul jet2 jet58))) (.add (.add (.mul (.x 3) jet593) (.mul jet143 jet6)) (.add (.mul jet2 jet58) (.mul jet6 jet143))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet592) (.mul jet130 jet19)) (.add (.mul jet28 jet129) (.mul jet19 jet130))) (.add (.add (.mul (.x 4) jet595) (.mul jet129 jet28)) (.add (.mul jet19 jet130) (.mul jet28 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) raw624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet599) (.mul jet115 jet6)) (.add (.mul jet7 jet58) (.mul jet6 jet115))) (.add (.add (.mul (.x 8) jet594) (.mul jet58 jet7)) (.add (.mul jet6 jet115) (.mul jet7 jet58)))))))) (.scale negOne raw633)))
def data634 : Step.Table :=
  [(0,[]),
   (1,[(1,coef2288),(4096,coef4948),(16777216,coef3699),(1073741824,coef4949)]),
   (2,[(65,coef632),(4160,coef4950),(262145,coef1478),(266240,coef4951),(16777280,coef4952),
     (17039360,coef4953),(1073741888,coef4954),(1074003968,coef4955),(68719476800,coef4956)])]
def raw635 : Step := (.save (.scale w54 raw634))
def data635 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4957),(4096,coef4958),(16777216,coef4959),(1073741824,coef4960)]),
   (2,[(65,coef1458),(4160,coef4961),(262145,coef4962),(266240,coef4963),(16777280,coef4964),
     (17039360,coef4965),(1073741888,coef4966),(1074003968,coef4967),(68719476800,coef4968)])]
def raw636 : Step := (.wrap (.add (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet594) (.mul jet58 jet2)) (.add (.mul jet6 jet143) (.mul jet2 jet58))) (.add (.add (.mul (.x 3) jet593) (.mul jet143 jet6)) (.add (.mul jet2 jet58) (.mul jet6 jet143))))) (.scale w10 (.add (.add (.add (.mul (.x 1) raw624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet578) (.mul jet128 jet4)) (.add (.mul jet1 jet82) (.mul jet4 jet128))) (.add (.add (.mul (.x 5) raw623) (.mul jet82 jet1)) (.add (.mul jet4 jet128) (.mul jet1 jet82)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet599) (.mul jet115 jet6)) (.add (.mul jet7 jet58) (.mul jet6 jet115))) (.add (.add (.mul (.x 8) jet594) (.mul jet58 jet7)) (.add (.mul jet6 jet115) (.mul jet7 jet58)))))) (.scale w45 raw635)))
def data636 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4969),(16777216,coef4969)]),
   (2,[(4160,coef4970),(16777280,coef4971),(1074003968,coef4972),(68719476800,coef4973)])]
def raw637 : Step := (.wrap (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 1) raw624) (.mul jet131 jet19)) (.add (.mul jet5 jet129) (.mul jet19 jet131))) (.add (.add (.mul (.x 6) jet595) (.mul jet129 jet5)) (.add (.mul jet19 jet131) (.mul jet5 jet129))))) (.scale w0 (.add (.add (.add (.mul (.x 5) raw624) (.mul jet131 jet1)) (.add (.mul jet5 jet128) (.mul jet1 jet131))) (.add (.add (.mul (.x 6) jet578) (.mul jet128 jet5)) (.add (.mul jet1 jet131) (.mul jet5 jet128)))))) (.zero)))
def data637 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4974),(16777216,coef4974),(1073741824,coef4975)]),
   (2,[(65,coef724),(4160,coef4976),(262145,coef4977),(266240,coef4978),(16777280,coef4979),
     (17039360,coef4980),(1073741888,coef4981),(1074003968,coef3691),(68719476800,coef4716)])]
def raw638 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet587) (.mul jet27 jet6)) (.add (.mul jet20 jet58) (.mul jet6 jet27))) (.add (.add (.mul (.x 4) jet593) (.mul jet143 jet28)) (.add (.mul jet2 jet130) (.mul jet28 jet143)))) (.add (.add (.mul (.x 5) jet564) (.mul jet54 jet1)) (.add (.mul jet23 jet128) (.mul jet1 jet54)))))
def raw639 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet616) (.mul jet56 jet2)) (.add (.mul jet38 jet143) (.mul jet2 jet56))) (.add (.add (.mul (.x 1) jet564) (.mul jet54 jet19)) (.add (.mul jet23 jet129) (.mul jet19 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet576) (.mul jet57 jet2)) (.add (.mul jet39 jet143) (.mul jet2 jet57))) (.add (.add (.mul (.x 5) jet564) (.mul jet54 jet1)) (.add (.mul jet23 jet128) (.mul jet1 jet54)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet563) (.mul jet67 jet19)) (.add (.mul jet14 jet129) (.mul jet19 jet67))) (.add (.add (.mul (.x 8) jet616) (.mul jet56 jet7)) (.add (.mul jet38 jet115) (.mul jet7 jet56)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet570) (.mul jet80 jet6)) (.add (.mul jet40 jet58) (.mul jet6 jet80))) (.add (.add (.mul (.x 6) jet596) (.mul jet55 jet5)) (.add (.mul jet41 jet131) (.mul jet5 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67))) (.add (.add (.mul (.x 8) jet576) (.mul jet57 jet7)) (.add (.mul jet39 jet115) (.mul jet7 jet57)))))))) (.scale negOne raw638)))
def data639 : Step.Table :=
  [(0,[]),
   (1,[(1,w63),(4096,coef4957),(16777216,coef4982),(1073741824,coef4983)]),
   (2,[(65,coef1908),(4160,coef4984),(262145,coef4985),(266240,coef4986),(16777280,coef4987),
     (17039360,coef4988),(1073741888,coef4989),(1074003968,coef4191),(68719476800,coef4990)])]
def raw640 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) jet51) (.mul jet22 jet2)) (.add (.mul (.x 3) jet27) (.mul jet20 jet6)))) (.scale w0 (.add (.add (.mul (.x 1) jet52) (.mul jet11 jet19)) (.add (.mul (.x 4) jet62) (.mul jet9 jet28))))) (.scale w11 (.add (.add (.mul (.x 1) jet34) (.mul jet12 jet19)) (.add (.mul (.x 6) jet62) (.mul jet9 jet5))))) (.scale w11 (.add (.add (.mul (.x 3) jet18) (.mul jet13 jet6)) (.add (.mul (.x 8) jet51) (.mul jet22 jet7))))) (.scale w46 jet161)))
def raw641 : Step := (.save (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet62) (.mul jet9 jet2)) (.add (.mul (.x 1) jet27) (.mul jet20 jet19)))) (.scale w1 (.add (.add (.mul (.x 0) jet61) (.mul jet8 jet2)) (.add (.mul (.x 5) jet27) (.mul jet20 jet1))))) (.scale w2 (.add (.add (.mul (.x 1) jet18) (.mul jet13 jet19)) (.add (.mul (.x 8) jet62) (.mul jet9 jet7))))) (.scale w3 (.add (.add (.mul (.x 3) jet34) (.mul jet12 jet6)) (.add (.mul (.x 6) jet51) (.mul jet22 jet5))))) (.scale w1 (.add (.add (.mul (.x 5) jet18) (.mul jet13 jet1)) (.add (.mul (.x 8) jet61) (.mul jet8 jet7))))) (.add (.scale w1 jet173) (.scale w44 jet168))))
def raw642 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet63) (.mul jet21 jet2)) (.add (.mul (.x 7) jet27) (.mul jet20 jet3)))) (.scale w1 (.add (.add (.mul (.x 1) jet34) (.mul jet12 jet19)) (.add (.mul (.x 6) jet62) (.mul jet9 jet5))))) (.scale w1 (.add (.add (.mul (.x 3) jet18) (.mul jet13 jet6)) (.add (.mul (.x 8) jet51) (.mul jet22 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet34) (.mul jet12 jet1)) (.add (.mul (.x 6) jet61) (.mul jet8 jet5))))) (.scale w1 jet161)))
def raw643 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet27) (.mul jet20 jet2)) (.add (.mul (.x 0) jet27) (.mul jet20 jet2)))) (.scale w17 (.add (.add (.mul (.x 2) jet33) (.mul jet10 jet4)) (.add (.mul (.x 2) jet33) (.mul jet10 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet34) (.mul jet12 jet4)) (.add (.mul (.x 6) jet33) (.mul jet10 jet5))))) (.scale w18 (.add (.add (.mul (.x 3) jet63) (.mul jet21 jet6)) (.add (.mul (.x 7) jet51) (.mul jet22 jet3))))) (.scale w19 (.add (.add (.mul (.x 4) jet52) (.mul jet11 jet28)) (.add (.mul (.x 4) jet52) (.mul jet11 jet28))))) (.scale w20 (.add (.add (.mul (.x 4) jet34) (.mul jet12 jet28)) (.add (.mul (.x 6) jet52) (.mul jet11 jet5))))) (.scale w21 (.add (.add (.mul (.x 6) jet34) (.mul jet12 jet5)) (.add (.mul (.x 6) jet34) (.mul jet12 jet5))))) (.zero)))
def raw644 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) raw640) (.mul jet147 jet2)) (.add (.mul jet11 jet27) (.mul jet20 jet52))) (.add (.add (.mul (.x 1) jet180) (.mul jet154 jet19)) (.add (.mul jet28 jet62) (.mul jet9 jet130)))) (.add (.add (.mul (.x 2) jet606) (.mul jet107 jet4)) (.add (.mul jet29 jet33) (.mul jet10 jet53)))))
def raw645 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 0) raw640) (.mul jet147 jet2)) (.add (.mul jet11 jet27) (.mul jet20 jet52))) (.add (.add (.mul (.x 4) raw641) (.mul jet151 jet28)) (.add (.mul jet20 jet52) (.mul jet11 jet27))))) (.scale w0 (.add (.add (.add (.mul (.x 4) jet607) (.mul jet111 jet28)) (.add (.mul jet13 jet52) (.mul jet11 jet18))) (.add (.add (.mul (.x 8) raw640) (.mul jet147 jet7)) (.add (.mul jet11 jet18) (.mul jet13 jet52)))))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) raw642) (.mul jet152 jet2)) (.add (.mul jet6 jet27) (.mul jet20 jet58))) (.add (.add (.mul (.x 3) raw643) (.mul jet153 jet6)) (.add (.mul jet2 jet51) (.mul jet22 jet143))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet180) (.mul jet154 jet19)) (.add (.mul jet28 jet62) (.mul jet9 jet130))) (.add (.add (.mul (.x 4) jet174) (.mul jet155 jet28)) (.add (.mul jet19 jet52) (.mul jet11 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) jet181) (.mul jet156 jet19)) (.add (.mul jet5 jet62) (.mul jet9 jet131))) (.add (.add (.mul (.x 6) jet174) (.mul jet155 jet5)) (.add (.mul jet19 jet34) (.mul jet12 jet129)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet608) (.mul jet112 jet6)) (.add (.mul jet7 jet51) (.mul jet22 jet115))) (.add (.add (.mul (.x 8) raw642) (.mul jet152 jet7)) (.add (.mul jet6 jet18) (.mul jet13 jet58)))))))) (.scale negOne raw644)))
def raw646 : Step := (.save (.add (.add (.add (.mul (.x 0) jet161) (.mul jet146 jet2)) (.add (.mul (.x 1) jet164) (.mul jet32 jet19))) (.add (.mul (.x 2) jet85) (.mul jet89 jet4))))
def raw647 : Step := (.save (.add (.add (.add (.add (.add (.scale w60 (.wrap raw645)) (.wrap raw639)) (.scale w47 (.wrap jet605))) (.scale w47 raw646)) jet611) (.wrap jet610)))
def data647 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1468),(4096,coef4991),(16777216,coef4992),(1073741824,coef3692)]),
   (2,[(65,coef4993),(4160,coef4994),(262145,coef4995),(266240,coef4996),(16777280,coef4997),
     (17039360,coef4998),(1073741888,coef4999),(1074003968,coef2832),(68719476800,coef5000)])]
def raw648 : Step := (.wrap (.add (.add (.add (.scale w47 jet603) (.scale w47 raw639)) (.scale w1 jet605)) (.scale w1 raw647)))
def data648 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4530),(4096,coef5001),(16777216,coef5002),(1073741824,coef4530)]),
   (2,[(65,coef4993),(4160,coef5003),(262145,coef5004),(266240,coef5005),(16777280,coef5006),
     (17039360,coef5007),(1073741888,coef4999),(1074003968,coef5008),(68719476800,coef5009)])]

theorem batch19 :
    (((raw622.verify data622 &&
    (raw623.verify data623 &&
    raw624.verify data624)) &&
    (raw627.verify data627 &&
    (raw628.verify data628 &&
    raw632.verify data632))) &&
    ((raw634.verify data634 &&
    (raw635.verify data635 &&
    raw636.verify data636)) &&
    ((raw637.verify data637 &&
    raw639.verify data639) &&
    (raw647.verify data647 &&
    raw648.verify data648)))) = true := by
  decide +kernel

def jet622 : Step := raw622.supply data622 (Step.lhs (Step.lhs (Step.lhs batch19)))
def jet623 : Step := raw623.supply data623 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch19))))
def jet624 : Step := raw624.supply data624 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch19))))
def jet627 : Step := raw627.supply data627 (Step.lhs (Step.rhs (Step.lhs batch19)))
def jet628 : Step := raw628.supply data628 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch19))))
def jet632 : Step := raw632.supply data632 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch19))))
def jet634 : Step := raw634.supply data634 (Step.lhs (Step.lhs (Step.rhs batch19)))
def jet635 : Step := raw635.supply data635 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch19))))
def jet636 : Step := raw636.supply data636 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch19))))
def jet637 : Step := raw637.supply data637 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch19))))
def jet639 : Step := raw639.supply data639 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch19))))
def jet647 : Step := raw647.supply data647 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch19))))
def jet648 : Step := raw648.supply data648 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch19))))

end
end Ericksen.AppendixJ.Contact
