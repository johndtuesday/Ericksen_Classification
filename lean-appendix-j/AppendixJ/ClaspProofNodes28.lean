import AppendixJ.ClaspProofNodes27

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw793 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet757) (.mul jet138 jet23)) (.add (.mul jet13 jet90) (.mul jet23 jet138))) (.add (.add (.mul (.x 1) jet766) (.mul jet140 jet38)) (.add (.mul jet7 jet203) (.mul jet38 jet140)))) (.add (.add (.mul (.x 2) jet741) (.mul jet136 jet44)) (.add (.mul jet14 jet94) (.mul jet44 jet136)))))
def raw794 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet747) (.mul jet233 jet38)) (.add (.mul jet8 jet203) (.mul jet38 jet233))) (.add (.add (.mul (.x 5) jet756) (.mul jet214 jet39)) (.add (.mul jet9 jet79) (.mul jet39 jet214))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet782) (.mul jet243 jet44)) (.add (.mul jet10 jet94) (.mul jet44 jet243))) (.add (.add (.mul (.x 2) jet782) (.mul jet243 jet44)) (.add (.mul jet10 jet94) (.mul jet44 jet243)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet783) (.mul jet213 jet44)) (.add (.mul jet11 jet94) (.mul jet44 jet213))) (.add (.add (.mul (.x 4) jet782) (.mul jet243 jet29)) (.add (.mul jet10 jet257) (.mul jet29 jet243)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet755) (.mul jet215 jet44)) (.add (.mul jet12 jet94) (.mul jet44 jet215))) (.add (.add (.mul (.x 6) jet782) (.mul jet243 jet40)) (.add (.mul jet10 jet125) (.mul jet40 jet243)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet783) (.mul jet213 jet29)) (.add (.mul jet11 jet257) (.mul jet29 jet213))) (.add (.add (.mul (.x 4) jet783) (.mul jet213 jet29)) (.add (.mul jet11 jet257) (.mul jet29 jet213)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet755) (.mul jet215 jet40)) (.add (.mul jet12 jet125) (.mul jet40 jet215))) (.add (.add (.mul (.x 6) jet755) (.mul jet215 jet40)) (.add (.mul jet12 jet125) (.mul jet40 jet215)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet757) (.mul jet138 jet14)) (.add (.mul jet13 jet136) (.mul jet14 jet138))) (.add (.add (.mul (.x 8) jet757) (.mul jet138 jet14)) (.add (.mul jet13 jet136) (.mul jet14 jet138)))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet748) (.mul jet244 jet23)) (.add (.mul jet1 jet90) (.mul jet23 jet244))) (.add (.add (.mul (.x 5) jet760) (.mul jet208 jet39)) (.add (.mul jet2 jet79) (.mul jet39 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet767) (.mul jet237 jet44)) (.add (.mul jet3 jet94) (.mul jet44 jet237))) (.add (.add (.mul (.x 7) jet791) (.mul jet235 jet35)) (.add (.mul jet4 jet92) (.mul jet35 jet235)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet792) (.mul jet239 jet41)) (.add (.mul jet5 jet127) (.mul jet41 jet239))) (.add (.add (.mul (.x 6) jet761) (.mul jet238 jet40)) (.add (.mul jet6 jet125) (.mul jet40 jet238)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet766) (.mul jet140 jet39)) (.add (.mul jet7 jet79) (.mul jet39 jet140))) (.add (.add (.mul (.x 8) jet748) (.mul jet244 jet14)) (.add (.mul jet1 jet136) (.mul jet14 jet244)))))))) (.scale negOne raw793)))
def raw795 : Step := (.save (.scale w55 raw794))
def raw796 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet748) (.mul jet244 jet23)) (.add (.mul jet1 jet90) (.mul jet23 jet244))) (.add (.add (.mul (.x 5) jet760) (.mul jet208 jet39)) (.add (.mul jet2 jet79) (.mul jet39 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet767) (.mul jet237 jet44)) (.add (.mul jet3 jet94) (.mul jet44 jet237))) (.add (.add (.mul (.x 7) jet791) (.mul jet235 jet35)) (.add (.mul jet4 jet92) (.mul jet35 jet235)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet792) (.mul jet239 jet41)) (.add (.mul jet5 jet127) (.mul jet41 jet239))) (.add (.add (.mul (.x 6) jet761) (.mul jet238 jet40)) (.add (.mul jet6 jet125) (.mul jet40 jet238)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet766) (.mul jet140 jet39)) (.add (.mul jet7 jet79) (.mul jet39 jet140))) (.add (.add (.mul (.x 8) jet748) (.mul jet244 jet14)) (.add (.mul jet1 jet136) (.mul jet14 jet244)))))) (.scale w44 raw795)))
def raw797 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet754) (.mul jet206 jet23)) (.add (.mul jet20 jet90) (.mul jet23 jet206))) (.add (.add (.mul (.x 1) jet760) (.mul jet208 jet38)) (.add (.mul jet2 jet203) (.mul jet38 jet208)))) (.add (.add (.mul (.x 2) jet742) (.mul jet90 jet44)) (.add (.mul jet23 jet94) (.mul jet44 jet90)))))
def raw798 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet754) (.mul jet206 jet23)) (.add (.mul jet20 jet90) (.mul jet23 jet206))) (.add (.add (.mul (.x 0) jet754) (.mul jet206 jet23)) (.add (.mul jet20 jet90) (.mul jet23 jet206))))) (.scale w17 (.add (.add (.add (.mul (.x 2) jet782) (.mul jet243 jet44)) (.add (.mul jet10 jet94) (.mul jet44 jet243))) (.add (.add (.mul (.x 2) jet782) (.mul jet243 jet44)) (.add (.mul jet10 jet94) (.mul jet44 jet243)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet755) (.mul jet215 jet44)) (.add (.mul jet12 jet94) (.mul jet44 jet215))) (.add (.add (.mul (.x 6) jet782) (.mul jet243 jet40)) (.add (.mul jet10 jet125) (.mul jet40 jet243)))))) (.scale w18 (.add (.add (.add (.mul (.x 3) jet753) (.mul jet249 jet41)) (.add (.mul jet21 jet127) (.mul jet41 jet249))) (.add (.add (.mul (.x 7) jet758) (.mul jet212 jet35)) (.add (.mul jet22 jet92) (.mul jet35 jet212)))))) (.scale w19 (.add (.add (.add (.mul (.x 4) jet783) (.mul jet213 jet29)) (.add (.mul jet11 jet257) (.mul jet29 jet213))) (.add (.add (.mul (.x 4) jet783) (.mul jet213 jet29)) (.add (.mul jet11 jet257) (.mul jet29 jet213)))))) (.scale w20 (.add (.add (.add (.mul (.x 4) jet755) (.mul jet215 jet29)) (.add (.mul jet12 jet257) (.mul jet29 jet215))) (.add (.add (.mul (.x 6) jet783) (.mul jet213 jet40)) (.add (.mul jet11 jet125) (.mul jet40 jet213)))))) (.scale w21 (.add (.add (.add (.mul (.x 6) jet755) (.mul jet215 jet40)) (.add (.mul jet12 jet125) (.mul jet40 jet215))) (.add (.add (.mul (.x 6) jet755) (.mul jet215 jet40)) (.add (.mul jet12 jet125) (.mul jet40 jet215)))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet762) (.mul jet234 jet23)) (.add (.mul jet19 jet90) (.mul jet23 jet234))) (.add (.add (.mul (.x 1) jet760) (.mul jet208 jet38)) (.add (.mul jet2 jet203) (.mul jet38 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet748) (.mul jet244 jet23)) (.add (.mul jet1 jet90) (.mul jet23 jet244))) (.add (.add (.mul (.x 5) jet760) (.mul jet208 jet39)) (.add (.mul jet2 jet79) (.mul jet39 jet208)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet766) (.mul jet140 jet38)) (.add (.mul jet7 jet203) (.mul jet38 jet140))) (.add (.add (.mul (.x 8) jet762) (.mul jet234 jet14)) (.add (.mul jet19 jet136) (.mul jet14 jet234)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet792) (.mul jet239 jet41)) (.add (.mul jet5 jet127) (.mul jet41 jet239))) (.add (.add (.mul (.x 6) jet761) (.mul jet238 jet40)) (.add (.mul jet6 jet125) (.mul jet40 jet238)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet766) (.mul jet140 jet39)) (.add (.mul jet7 jet79) (.mul jet39 jet140))) (.add (.add (.mul (.x 8) jet748) (.mul jet244 jet14)) (.add (.mul jet1 jet136) (.mul jet14 jet244)))))))) (.scale negOne raw797)))
def raw799 : Step := (.save (.add (.scale w1 raw798) (.scale w47 raw794)))
def raw800 : Step := (.save (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet762) (.mul jet234 jet23)) (.add (.mul jet19 jet90) (.mul jet23 jet234))) (.add (.add (.mul (.x 1) jet760) (.mul jet208 jet38)) (.add (.mul jet2 jet203) (.mul jet38 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet748) (.mul jet244 jet23)) (.add (.mul jet1 jet90) (.mul jet23 jet244))) (.add (.add (.mul (.x 5) jet760) (.mul jet208 jet39)) (.add (.mul jet2 jet79) (.mul jet39 jet208)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet766) (.mul jet140 jet38)) (.add (.mul jet7 jet203) (.mul jet38 jet140))) (.add (.add (.mul (.x 8) jet762) (.mul jet234 jet14)) (.add (.mul jet19 jet136) (.mul jet14 jet234)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet792) (.mul jet239 jet41)) (.add (.mul jet5 jet127) (.mul jet41 jet239))) (.add (.add (.mul (.x 6) jet761) (.mul jet238 jet40)) (.add (.mul jet6 jet125) (.mul jet40 jet238)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet766) (.mul jet140 jet39)) (.add (.mul jet7 jet79) (.mul jet39 jet140))) (.add (.add (.mul (.x 8) jet748) (.mul jet244 jet14)) (.add (.mul jet1 jet136) (.mul jet14 jet244)))))) (.add (.scale w1 raw799) (.scale w44 raw795))))
def raw801 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet783) (.mul jet213 jet23)) (.add (.mul jet11 jet90) (.mul jet23 jet213))) (.add (.add (.mul (.x 1) jet759) (.mul jet236 jet38)) (.add (.mul jet28 jet203) (.mul jet38 jet236)))) (.add (.add (.mul (.x 2) jet744) (.mul jet257 jet44)) (.add (.mul jet29 jet94) (.mul jet44 jet257)))))
def raw802 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 0) jet783) (.mul jet213 jet23)) (.add (.mul jet11 jet90) (.mul jet23 jet213))) (.add (.add (.mul (.x 4) jet754) (.mul jet206 jet29)) (.add (.mul jet20 jet257) (.mul jet29 jet206))))) (.scale w0 (.add (.add (.add (.mul (.x 4) jet757) (.mul jet138 jet29)) (.add (.mul jet13 jet257) (.mul jet29 jet138))) (.add (.add (.mul (.x 8) jet783) (.mul jet213 jet14)) (.add (.mul jet11 jet136) (.mul jet14 jet213)))))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet761) (.mul jet238 jet23)) (.add (.mul jet6 jet90) (.mul jet23 jet238))) (.add (.add (.mul (.x 3) jet760) (.mul jet208 jet41)) (.add (.mul jet2 jet127) (.mul jet41 jet208))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet759) (.mul jet236 jet38)) (.add (.mul jet28 jet203) (.mul jet38 jet236))) (.add (.add (.mul (.x 4) jet762) (.mul jet234 jet29)) (.add (.mul jet19 jet257) (.mul jet29 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet766) (.mul jet140 jet41)) (.add (.mul jet7 jet127) (.mul jet41 jet140))) (.add (.add (.mul (.x 8) jet761) (.mul jet238 jet14)) (.add (.mul jet6 jet136) (.mul jet14 jet238)))))))) (.scale negOne raw801)))
def raw803 : Step := (.save (.scale w54 raw802))
def data803 : Step.Table :=
  [(0,[]),
   (1,[])]
def raw804 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet761) (.mul jet238 jet23)) (.add (.mul jet6 jet90) (.mul jet23 jet238))) (.add (.add (.mul (.x 3) jet760) (.mul jet208 jet41)) (.add (.mul jet2 jet127) (.mul jet41 jet208))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet748) (.mul jet244 jet44)) (.add (.mul jet1 jet94) (.mul jet44 jet244))) (.add (.add (.mul (.x 5) jet791) (.mul jet235 jet39)) (.add (.mul jet4 jet79) (.mul jet39 jet235)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet766) (.mul jet140 jet41)) (.add (.mul jet7 jet127) (.mul jet41 jet140))) (.add (.add (.mul (.x 8) jet761) (.mul jet238 jet14)) (.add (.mul jet6 jet136) (.mul jet14 jet238)))))) (.scale w45 raw803)))
def data804 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6238),(4160,coef6239),(16777280,coef2321)])]
def raw805 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet238) (.mul jet6 jet23)) (.add (.mul (.x 3) jet208) (.mul jet2 jet41)))) (.scale w10 (.add (.add (.mul (.x 1) jet239) (.mul jet5 jet38)) (.add (.mul (.x 6) jet234) (.mul jet19 jet40))))) (.scale w0 (.add (.add (.mul (.x 2) jet244) (.mul jet1 jet44)) (.add (.mul (.x 5) jet235) (.mul jet4 jet39))))) (.scale w10 (.add (.add (.mul (.x 3) jet140) (.mul jet7 jet41)) (.add (.mul (.x 8) jet238) (.mul jet6 jet14))))) (.scale w45 jet270)))
def data805 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4097,coef4730),(8192,coef6240),(262208,coef836),(16777217,coef4730),(16781312,coef3010),
     (33554432,coef4973),(1073745920,coef5743),(1090519040,coef5743)])]
def raw806 : Step := (.save (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234))))) (.scale w0 (.add (.add (.add (.mul (.x 5) jet792) (.mul jet239 jet39)) (.add (.mul jet5 jet79) (.mul jet39 jet239))) (.add (.add (.mul (.x 6) jet748) (.mul jet244 jet40)) (.add (.mul jet1 jet125) (.mul jet40 jet244)))))) (.zero)))
def data806 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef514),(4160,coef6241),(262145,coef6242),(266240,coef6243),(16777280,coef6244),
     (1073741888,coef6245),(68719476800,coef6246)])]
def raw807 : Step := (.save (.add (.add (.scale w0 (.add (.add (.mul (.x 1) jet239) (.mul jet5 jet38)) (.add (.mul (.x 6) jet234) (.mul jet19 jet40)))) (.scale w0 (.add (.add (.mul (.x 5) jet239) (.mul jet5 jet39)) (.add (.mul (.x 6) jet244) (.mul jet1 jet40))))) (.zero)))
def data807 : Step.Table :=
  [(0,[]),
   (1,[(64,coef249)]),
   (2,[(128,coef6247),(4097,coef164),(8192,coef2413),(262208,w0),(16777217,coef164),
     (16781312,coef161),(33554432,coef1542),(1073741825,w24),(1073745920,coef2907),(1090519040,coef163),
     (2147483648,coef462)])]
def raw808 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet754) (.mul jet206 jet41)) (.add (.mul jet20 jet127) (.mul jet41 jet206))) (.add (.add (.mul (.x 4) jet760) (.mul jet208 jet29)) (.add (.mul jet2 jet257) (.mul jet29 jet208)))) (.add (.add (.mul (.x 5) jet742) (.mul jet90 jet39)) (.add (.mul jet23 jet79) (.mul jet39 jet90)))))
def raw809 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet784) (.mul jet203 jet23)) (.add (.mul jet38 jet90) (.mul jet23 jet203))) (.add (.add (.mul (.x 1) jet742) (.mul jet90 jet38)) (.add (.mul jet23 jet203) (.mul jet38 jet90))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet746) (.mul jet79 jet23)) (.add (.mul jet39 jet90) (.mul jet23 jet79))) (.add (.add (.mul (.x 5) jet742) (.mul jet90 jet39)) (.add (.mul jet23 jet79) (.mul jet39 jet90)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet741) (.mul jet136 jet38)) (.add (.mul jet14 jet203) (.mul jet38 jet136))) (.add (.add (.mul (.x 8) jet784) (.mul jet203 jet14)) (.add (.mul jet38 jet136) (.mul jet14 jet203)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet745) (.mul jet125 jet41)) (.add (.mul jet40 jet127) (.mul jet41 jet125))) (.add (.add (.mul (.x 6) jet763) (.mul jet127 jet40)) (.add (.mul jet41 jet125) (.mul jet40 jet127)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet741) (.mul jet136 jet39)) (.add (.mul jet14 jet79) (.mul jet39 jet136))) (.add (.add (.mul (.x 8) jet746) (.mul jet79 jet14)) (.add (.mul jet39 jet136) (.mul jet14 jet79)))))))) (.scale negOne raw808)))
def raw810 : Step := (.save (.add (.add (.add (.mul (.x 3) jet231) (.mul jet146 jet41)) (.add (.mul (.x 4) jet270) (.mul jet32 jet29))) (.add (.mul (.x 5) jet300) (.mul jet89 jet39))))
def raw811 : Step := (.save (.add (.add (.add (.add (.scale w47 (.wrap jet772)) (.scale w47 raw810)) (.scale w47 (.wrap jet775))) jet779) (.wrap raw809)))
def data811 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6248),(4160,coef6249),(262145,coef6250),(266240,coef6251),(16777280,coef6252),
     (17039360,coef1442),(1073741888,coef6253),(1074003968,coef837),(68719476800,coef6254)])]
def raw812 : Step := (.save (.add (.add (.add (.scale w47 jet770) (.scale w47 raw809)) (.scale w1 jet772)) (.scale w1 raw811)))
def data812 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6255),(4160,coef6256),(262145,coef6257),(266240,coef6258),(16777280,coef6259),
     (17039360,coef6260),(1073741888,coef6261),(1074003968,coef649),(68719476800,coef6262)])]
def raw813 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet759) (.mul jet236 jet23)) (.add (.mul jet28 jet90) (.mul jet23 jet236))) (.add (.add (.mul (.x 4) jet760) (.mul jet208 jet29)) (.add (.mul jet2 jet257) (.mul jet29 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet761) (.mul jet238 jet38)) (.add (.mul jet6 jet203) (.mul jet38 jet238))) (.add (.add (.mul (.x 3) jet762) (.mul jet234 jet41)) (.add (.mul jet19 jet127) (.mul jet41 jet234)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet748) (.mul jet244 jet41)) (.add (.mul jet1 jet127) (.mul jet41 jet244))) (.add (.add (.mul (.x 5) jet761) (.mul jet238 jet39)) (.add (.mul jet6 jet79) (.mul jet39 jet238)))))) (.add (.scale w1 raw812) (.scale w1 jet781))))
def raw814 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet236) (.mul jet28 jet23)) (.add (.mul (.x 4) jet208) (.mul jet2 jet29)))) (.scale w1 (.add (.add (.mul (.x 1) jet238) (.mul jet6 jet38)) (.add (.mul (.x 3) jet234) (.mul jet19 jet41))))) (.scale w0 (.add (.add (.mul (.x 3) jet244) (.mul jet1 jet41)) (.add (.mul (.x 5) jet238) (.mul jet6 jet39))))) (.add (.scale w1 jet268) (.scale w1 jet274))))
def raw815 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet761) (.mul jet238 jet23)) (.add (.mul jet6 jet90) (.mul jet23 jet238))) (.add (.add (.mul (.x 3) jet760) (.mul jet208 jet41)) (.add (.mul jet2 jet127) (.mul jet41 jet208))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet759) (.mul jet236 jet38)) (.add (.mul jet28 jet203) (.mul jet38 jet236))) (.add (.add (.mul (.x 4) jet762) (.mul jet234 jet29)) (.add (.mul jet19 jet257) (.mul jet29 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet766) (.mul jet140 jet41)) (.add (.mul jet7 jet127) (.mul jet41 jet140))) (.add (.add (.mul (.x 8) jet761) (.mul jet238 jet14)) (.add (.mul jet6 jet136) (.mul jet14 jet238)))))) (.scale w46 raw803)))
def data815 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef4008),(4160,coef6263),(262145,coef2039),(266240,coef6264),(16777280,coef6265),
     (1073741888,coef452),(68719476800,coef6266)])]
def raw816 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) jet238) (.mul jet6 jet23)) (.add (.mul (.x 3) jet208) (.mul jet2 jet41)))) (.scale w0 (.add (.add (.mul (.x 1) jet236) (.mul jet28 jet38)) (.add (.mul (.x 4) jet234) (.mul jet19 jet29))))) (.scale w11 (.add (.add (.mul (.x 1) jet239) (.mul jet5 jet38)) (.add (.mul (.x 6) jet234) (.mul jet19 jet40))))) (.scale w11 (.add (.add (.mul (.x 3) jet140) (.mul jet7 jet41)) (.add (.mul (.x 8) jet238) (.mul jet6 jet14))))) (.scale w46 jet270)))
def data816 : Step.Table :=
  [(0,[]),
   (1,[(64,coef176)]),
   (2,[(128,coef342),(4097,coef1825),(8192,coef3837),(262208,w46),(16777217,coef1825),
     (16781312,coef514),(33554432,coef440),(1073741825,coef369),(1073745920,coef2389),(1090519040,coef181),
     (2147483648,coef369)])]
def raw817 : Step := (.save (.add (.add (.scale w38 (.add (.add (.add (.mul (.x 3) jet792) (.mul jet239 jet41)) (.add (.mul jet5 jet127) (.mul jet41 jet239))) (.add (.add (.mul (.x 6) jet761) (.mul jet238 jet40)) (.add (.mul jet6 jet125) (.mul jet40 jet238))))) (.scale w24 (.add (.add (.add (.mul (.x 4) jet767) (.mul jet237 jet29)) (.add (.mul jet3 jet257) (.mul jet29 jet237))) (.add (.add (.mul (.x 7) jet759) (.mul jet236 jet35)) (.add (.mul jet28 jet92) (.mul jet35 jet236)))))) (.scale w50 raw795)))
def data817 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef6267),(128,coef6268),(4097,coef6269),(8192,coef6270),(262208,coef6271),
     (524288,coef393),(16777217,coef6272),(16781312,coef6273),(33554432,coef6274),(1073741825,coef6275),
     (1073745920,coef6276),(1090519040,coef6277),(2147483648,coef6278)]),
   (3,[(66,coef6279),(192,coef6280),(4161,coef6281),(8256,coef6282),(262146,coef6283),
     (262272,coef6284),(266241,coef6285),(270336,coef6286),(524352,coef6287),(786432,coef1365),
     (16777281,coef6288),(16781376,coef6289),(17039361,coef6290),(17043456,coef6291),(33554496,coef6292),
     (33816576,coef6293),(1073741889,coef6294),(1073745984,coef6295),(1074003969,coef6296),(1074008064,coef6297),
     (1090519104,coef6298),(1090781184,coef6299),(2147483712,coef6300),(2147745792,coef6301),(68719476801,coef6302),
     (68719480896,coef6303),(68719738881,coef6304),(68719742976,coef3997),(68736254016,coef6305),(68736516096,coef6306),
     (69793218624,coef6307),(69793480704,coef6308),(137438953536,coef6309)])]
def raw818 : Step := (.save (.add (.zero) (.scale w1 raw803)))
def data818 : Step.Table :=
  [(0,[]),
   (1,[])]
def raw819 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.mul (.x 0) jet766) (.mul jet140 jet23)) (.add (.mul jet7 jet90) (.mul jet23 jet140))) (.add (.add (.mul (.x 8) jet760) (.mul jet208 jet14)) (.add (.mul jet2 jet136) (.mul jet14 jet208))))) (.scale w34 (.add (.add (.add (.mul (.x 2) jet791) (.mul jet235 jet44)) (.add (.mul jet4 jet94) (.mul jet44 jet235))) (.add (.add (.mul (.x 2) jet791) (.mul jet235 jet44)) (.add (.mul jet4 jet94) (.mul jet44 jet235)))))) (.scale w35 (.add (.add (.add (.mul (.x 2) jet792) (.mul jet239 jet44)) (.add (.mul jet5 jet94) (.mul jet44 jet239))) (.add (.add (.mul (.x 6) jet791) (.mul jet235 jet40)) (.add (.mul jet4 jet125) (.mul jet40 jet235)))))) (.scale w2 (.add (.add (.add (.mul (.x 3) jet761) (.mul jet238 jet41)) (.add (.mul jet6 jet127) (.mul jet41 jet238))) (.add (.add (.mul (.x 3) jet761) (.mul jet238 jet41)) (.add (.mul jet6 jet127) (.mul jet41 jet238)))))) (.scale w36 (.add (.add (.add (.mul (.x 4) jet759) (.mul jet236 jet29)) (.add (.mul jet28 jet257) (.mul jet29 jet236))) (.add (.add (.mul (.x 4) jet759) (.mul jet236 jet29)) (.add (.mul jet28 jet257) (.mul jet29 jet236)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet792) (.mul jet239 jet29)) (.add (.mul jet5 jet257) (.mul jet29 jet239))) (.add (.add (.mul (.x 6) jet759) (.mul jet236 jet40)) (.add (.mul jet28 jet125) (.mul jet40 jet236)))))) (.scale w37 (.add (.add (.add (.mul (.x 6) jet792) (.mul jet239 jet40)) (.add (.mul jet5 jet125) (.mul jet40 jet239))) (.add (.add (.mul (.x 6) jet792) (.mul jet239 jet40)) (.add (.mul jet5 jet125) (.mul jet40 jet239)))))) (.zero)))
def data819 : Step.Table :=
  [(0,[]),
   (1,[]),
   (3,[(66,coef6310),(192,coef6311),(4161,coef6312),(8256,coef6313),(262146,coef6314),
     (262272,coef6315),(266241,coef6316),(270336,coef6317),(524352,coef6318),(786432,coef727),
     (16777281,coef6319),(16781376,coef6320),(17039361,coef6321),(17043456,coef6322),(33554496,coef6323),
     (33816576,coef6324),(1073741889,coef6325),(1073745984,coef6326),(1074003969,coef6327),(1074008064,coef6328),
     (1090519104,coef6329),(1090781184,coef6330),(2147483712,coef6331),(2147745792,coef6332),(68719476801,coef6333),
     (68719480896,coef6334),(68719738881,coef6335),(68719742976,coef6336),(68736254016,coef6337),(68736516096,coef6338),
     (69793218624,coef6339),(69793480704,coef6340),(137438953536,coef6341)])]
def raw820 : Step := (.save (.add (.zero) (.scale w1 raw812)))
def data820 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6255),(4160,coef6256),(262145,coef6257),(266240,coef6258),(16777280,coef6259),
     (17039360,coef6260),(1073741888,coef6261),(1074003968,coef649),(68719476800,coef6262)])]
def raw821 : Step := (.save (.add (.zero) (.scale w1 jet781)))
def data821 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6118),(4160,coef6119),(262145,coef6110),(266240,coef6120),(16777280,coef6121),
     (17039360,coef4686),(1073741888,coef6122),(1074003968,coef827)])]
def raw822 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet767) (.mul jet237 jet23)) (.add (.mul jet3 jet90) (.mul jet23 jet237))) (.add (.add (.mul (.x 7) jet760) (.mul jet208 jet35)) (.add (.mul jet2 jet92) (.mul jet35 jet208))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234)))))) (.scale w1 (.add (.add (.add (.mul (.x 3) jet766) (.mul jet140 jet41)) (.add (.mul jet7 jet127) (.mul jet41 jet140))) (.add (.add (.mul (.x 8) jet761) (.mul jet238 jet14)) (.add (.mul jet6 jet136) (.mul jet14 jet238)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet792) (.mul jet239 jet39)) (.add (.mul jet5 jet79) (.mul jet39 jet239))) (.add (.add (.mul (.x 6) jet748) (.mul jet244 jet40)) (.add (.mul jet1 jet125) (.mul jet40 jet244)))))) (.scale w1 raw803)))
def raw823 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet237) (.mul jet3 jet23)) (.add (.mul (.x 7) jet208) (.mul jet2 jet35)))) (.scale w1 (.add (.add (.mul (.x 1) jet239) (.mul jet5 jet38)) (.add (.mul (.x 6) jet234) (.mul jet19 jet40))))) (.scale w1 (.add (.add (.mul (.x 3) jet140) (.mul jet7 jet41)) (.add (.mul (.x 8) jet238) (.mul jet6 jet14))))) (.scale w1 (.add (.add (.mul (.x 5) jet239) (.mul jet5 jet39)) (.add (.mul (.x 6) jet244) (.mul jet1 jet40))))) (.scale w1 jet270)))
def raw824 : Step := (.save (.add (.add (.add (.add (.add (.mul (.x 3) raw813) (.mul raw814 jet41)) (.add (.mul jet51 jet127) (.mul jet41 raw814))) (.add (.add (.mul jet22 jet761) (.mul jet238 jet212)) (.add (.mul jet6 jet758) (.mul jet212 jet238)))) (.add (.add (.add (.mul (.x 4) raw822) (.mul raw823 jet29)) (.add (.mul jet58 jet257) (.mul jet29 raw823))) (.add (.add (.mul jet6 jet759) (.mul jet236 jet238)) (.add (.mul jet28 jet761) (.mul jet238 jet236))))) (.add (.add (.add (.mul (.x 5) raw819) (.mul jet284 jet39)) (.add (.mul jet55 jet79) (.mul jet39 jet284))) (.add (.add (.mul jet41 jet748) (.mul jet244 jet127)) (.add (.mul jet1 jet763) (.mul jet127 jet244))))))
def raw825 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.add (.add (.mul (.x 0) raw796) (.mul jet294 jet23)) (.add (.mul jet18 jet90) (.mul jet23 jet294))) (.add (.add (.mul jet13 jet760) (.mul jet208 jet138)) (.add (.mul jet2 jet757) (.mul jet138 jet208)))) (.add (.add (.add (.mul (.x 8) raw800) (.mul jet288 jet14)) (.add (.mul jet27 jet136) (.mul jet14 jet288))) (.add (.add (.mul jet20 jet766) (.mul jet140 jet206)) (.add (.mul jet7 jet754) (.mul jet206 jet140)))))) (.scale w34 (.add (.add (.add (.add (.mul (.x 2) raw804) (.mul raw805 jet44)) (.add (.mul jet33 jet94) (.mul jet44 raw805))) (.add (.add (.mul jet10 jet791) (.mul jet235 jet243)) (.add (.mul jet4 jet782) (.mul jet243 jet235)))) (.add (.add (.add (.mul (.x 2) raw804) (.mul raw805 jet44)) (.add (.mul jet33 jet94) (.mul jet44 raw805))) (.add (.add (.mul jet10 jet791) (.mul jet235 jet243)) (.add (.mul jet4 jet782) (.mul jet243 jet235))))))) (.scale w35 (.add (.add (.add (.add (.mul (.x 2) raw806) (.mul raw807 jet44)) (.add (.mul jet34 jet94) (.mul jet44 raw807))) (.add (.add (.mul jet12 jet791) (.mul jet235 jet215)) (.add (.mul jet4 jet755) (.mul jet215 jet235)))) (.add (.add (.add (.mul (.x 6) raw804) (.mul raw805 jet40)) (.add (.mul jet33 jet125) (.mul jet40 raw805))) (.add (.add (.mul jet10 jet792) (.mul jet239 jet243)) (.add (.mul jet5 jet782) (.mul jet243 jet239))))))) (.scale w2 (.add (.add (.add (.add (.mul (.x 3) raw813) (.mul raw814 jet41)) (.add (.mul jet51 jet127) (.mul jet41 raw814))) (.add (.add (.mul jet22 jet761) (.mul jet238 jet212)) (.add (.mul jet6 jet758) (.mul jet212 jet238)))) (.add (.add (.add (.mul (.x 3) raw813) (.mul raw814 jet41)) (.add (.mul jet51 jet127) (.mul jet41 raw814))) (.add (.add (.mul jet22 jet761) (.mul jet238 jet212)) (.add (.mul jet6 jet758) (.mul jet212 jet238))))))) (.scale w36 (.add (.add (.add (.add (.mul (.x 4) raw815) (.mul raw816 jet29)) (.add (.mul jet52 jet257) (.mul jet29 raw816))) (.add (.add (.mul jet11 jet759) (.mul jet236 jet213)) (.add (.mul jet28 jet783) (.mul jet213 jet236)))) (.add (.add (.add (.mul (.x 4) raw815) (.mul raw816 jet29)) (.add (.mul jet52 jet257) (.mul jet29 raw816))) (.add (.add (.mul jet11 jet759) (.mul jet236 jet213)) (.add (.mul jet28 jet783) (.mul jet213 jet236))))))) (.scale w30 (.add (.add (.add (.add (.mul (.x 4) raw806) (.mul raw807 jet29)) (.add (.mul jet34 jet257) (.mul jet29 raw807))) (.add (.add (.mul jet12 jet759) (.mul jet236 jet215)) (.add (.mul jet28 jet755) (.mul jet215 jet236)))) (.add (.add (.add (.mul (.x 6) raw815) (.mul raw816 jet40)) (.add (.mul jet52 jet125) (.mul jet40 raw816))) (.add (.add (.mul jet11 jet792) (.mul jet239 jet213)) (.add (.mul jet5 jet783) (.mul jet213 jet239))))))) (.scale w37 (.add (.add (.add (.add (.mul (.x 6) raw806) (.mul raw807 jet40)) (.add (.mul jet34 jet125) (.mul jet40 raw807))) (.add (.add (.mul jet12 jet792) (.mul jet239 jet215)) (.add (.mul jet5 jet755) (.mul jet215 jet239)))) (.add (.add (.add (.mul (.x 6) raw806) (.mul raw807 jet40)) (.add (.mul jet34 jet125) (.mul jet40 raw807))) (.add (.add (.mul jet12 jet792) (.mul jet239 jet215)) (.add (.mul jet5 jet755) (.mul jet215 jet239))))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.add (.add (.mul (.x 0) raw817) (.mul jet406 jet23)) (.add (.mul jet53 jet90) (.mul jet23 jet406))) (.add (.add (.mul jet29 jet760) (.mul jet208 jet257)) (.add (.mul jet2 jet744) (.mul jet257 jet208)))) (.add (.add (.add (.mul (.x 4) raw818) (.mul jet271 jet29)) (.add (.mul jet54 jet257) (.mul jet29 jet271))) (.add (.add (.mul jet23 jet759) (.mul jet236 jet90)) (.add (.mul jet28 jet742) (.mul jet90 jet236)))))) (.scale w1 (.add (.add (.add (.add (.mul (.x 1) raw819) (.mul jet284 jet38)) (.add (.mul jet55 jet203) (.mul jet38 jet284))) (.add (.add (.mul jet41 jet762) (.mul jet234 jet127)) (.add (.mul jet19 jet763) (.mul jet127 jet234)))) (.add (.add (.add (.mul (.x 3) raw820) (.mul jet269 jet41)) (.add (.mul jet56 jet127) (.mul jet41 jet269))) (.add (.add (.mul jet38 jet761) (.mul jet238 jet203)) (.add (.mul jet6 jet784) (.mul jet203 jet238))))))) (.scale w0 (.add (.add (.add (.add (.mul (.x 3) raw821) (.mul jet275 jet41)) (.add (.mul jet57 jet127) (.mul jet41 jet275))) (.add (.add (.mul jet39 jet761) (.mul jet238 jet79)) (.add (.mul jet6 jet746) (.mul jet79 jet238)))) (.add (.add (.add (.mul (.x 5) raw819) (.mul jet284 jet39)) (.add (.mul jet55 jet79) (.mul jet39 jet284))) (.add (.add (.mul jet41 jet748) (.mul jet244 jet127)) (.add (.mul jet1 jet763) (.mul jet127 jet244))))))))) (.scale negOne raw824)))
def data825 : Step.Table :=
  [(3,[(66,coef6342),(192,coef6343),(4161,coef6344),(8256,coef6345),(262146,coef6346),
     (262272,coef6347),(266241,coef6348),(270336,coef6349),(524352,coef6350),(786432,coef6351),
     (16777281,coef6352),(16781376,coef6353),(17039361,coef6354),(17043456,coef6355),(33554496,coef6356),
     (33816576,coef6357),(1073741889,coef6358),(1073745984,coef6359),(1074003969,coef6360),(1074008064,coef6361),
     (1090519104,coef6362),(1090781184,coef6363),(2147483712,coef6364),(2147745792,coef6365),(68719476801,coef6366),
     (68719480896,coef6367),(68719738881,coef6368),(68719742976,coef6369),(68736254016,coef6370),(68736516096,coef6371),
     (69793218624,coef6372),(69793480704,coef6373),(137438953536,coef6374)])]
def raw826 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet782) (.mul jet243 jet23)) (.add (.mul jet10 jet90) (.mul jet23 jet243))) (.add (.add (.mul (.x 1) jet791) (.mul jet235 jet38)) (.add (.mul jet4 jet203) (.mul jet38 jet235)))) (.add (.add (.mul (.x 2) jet743) (.mul jet94 jet44)) (.add (.mul jet44 jet94) (.mul jet44 jet94)))))
def raw827 : Step := (.save (.add (.add (.add (.add (.add (.scale w22 (.add (.add (.add (.mul (.x 0) jet783) (.mul jet213 jet23)) (.add (.mul jet11 jet90) (.mul jet23 jet213))) (.add (.add (.mul (.x 4) jet754) (.mul jet206 jet29)) (.add (.mul jet20 jet257) (.mul jet29 jet206))))) (.scale w22 (.add (.add (.add (.mul (.x 1) jet753) (.mul jet249 jet38)) (.add (.mul jet21 jet203) (.mul jet38 jet249))) (.add (.add (.mul (.x 7) jet756) (.mul jet214 jet35)) (.add (.mul jet9 jet92) (.mul jet35 jet214)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet757) (.mul jet138 jet44)) (.add (.mul jet13 jet94) (.mul jet44 jet138))) (.add (.add (.mul (.x 8) jet782) (.mul jet243 jet14)) (.add (.mul jet10 jet136) (.mul jet14 jet243)))))) (.scale w23 (.add (.add (.add (.mul (.x 5) jet753) (.mul jet249 jet39)) (.add (.mul jet21 jet79) (.mul jet39 jet249))) (.add (.add (.mul (.x 7) jet747) (.mul jet233 jet35)) (.add (.mul jet8 jet92) (.mul jet35 jet233)))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet761) (.mul jet238 jet23)) (.add (.mul jet6 jet90) (.mul jet23 jet238))) (.add (.add (.mul (.x 3) jet760) (.mul jet208 jet41)) (.add (.mul jet2 jet127) (.mul jet41 jet208))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet792) (.mul jet239 jet38)) (.add (.mul jet5 jet203) (.mul jet38 jet239))) (.add (.add (.mul (.x 6) jet762) (.mul jet234 jet40)) (.add (.mul jet19 jet125) (.mul jet40 jet234)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet748) (.mul jet244 jet44)) (.add (.mul jet1 jet94) (.mul jet44 jet244))) (.add (.add (.mul (.x 5) jet791) (.mul jet235 jet39)) (.add (.mul jet4 jet79) (.mul jet39 jet235)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet766) (.mul jet140 jet41)) (.add (.mul jet7 jet127) (.mul jet41 jet140))) (.add (.add (.mul (.x 8) jet761) (.mul jet238 jet14)) (.add (.mul jet6 jet136) (.mul jet14 jet238)))))))) (.scale negOne raw826)))
def raw828 : Step := (.save (.add (.scale w51 raw827) (.scale w52 raw802)))
def data828 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6375),(4160,coef6376),(262145,coef6377),(266240,coef6378),(16777280,coef6379),
     (17039360,coef1041),(1073741888,coef6380),(1074003968,coef347),(68719476800,coef6381)])]
def raw829 : Step := (.wrap (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet783) (.mul jet213 jet23)) (.add (.mul jet11 jet90) (.mul jet23 jet213))) (.add (.add (.mul (.x 4) jet754) (.mul jet206 jet29)) (.add (.mul jet20 jet257) (.mul jet29 jet206))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet758) (.mul jet212 jet38)) (.add (.mul jet22 jet203) (.mul jet38 jet212))) (.add (.add (.mul (.x 3) jet756) (.mul jet214 jet41)) (.add (.mul jet9 jet127) (.mul jet41 jet214)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet747) (.mul jet233 jet41)) (.add (.mul jet8 jet127) (.mul jet41 jet233))) (.add (.add (.mul (.x 5) jet758) (.mul jet212 jet39)) (.add (.mul jet22 jet79) (.mul jet39 jet212)))))) (.add (.scale w1 raw828) (.scale w1 jet751))))
def data829 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6382),(4160,coef6383),(262145,coef1461),(266240,coef2027),(16777280,coef6384),
     (17039360,coef3121),(1073741888,coef6385),(1074003968,coef632),(68719476800,coef6386)])]
def raw830 : Step := (.wrap (.add (.add (.scale w47 raw809) (.scale w1 raw811)) (.scale w44 jet780)))
def data830 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef6387),(4160,coef6388),(262145,coef6389),(266240,coef6390),(16777280,coef6391),
     (17039360,coef6105),(1073741888,coef6392),(1074003968,coef1041),(68719476800,coef6262)])]

theorem batch28 :
    ((((raw803.verify data803 &&
    raw804.verify data804) &&
    (raw805.verify data805 &&
    raw806.verify data806)) &&
    ((raw807.verify data807 &&
    raw811.verify data811) &&
    (raw812.verify data812 &&
    (raw815.verify data815 &&
    raw816.verify data816)))) &&
    (((raw817.verify data817 &&
    raw818.verify data818) &&
    (raw819.verify data819 &&
    raw820.verify data820)) &&
    ((raw821.verify data821 &&
    raw825.verify data825) &&
    (raw828.verify data828 &&
    (raw829.verify data829 &&
    raw830.verify data830))))) = true := by
  decide +kernel

def jet803 : Step := raw803.supply data803 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch28))))
def jet804 : Step := raw804.supply data804 (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch28))))
def jet805 : Step := raw805.supply data805 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch28))))
def jet806 : Step := raw806.supply data806 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch28))))
def jet807 : Step := raw807.supply data807 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch28))))
def jet811 : Step := raw811.supply data811 (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch28))))
def jet812 : Step := raw812.supply data812 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch28))))
def jet815 : Step := raw815.supply data815 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch28)))))
def jet816 : Step := raw816.supply data816 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch28)))))
def jet817 : Step := raw817.supply data817 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch28))))
def jet818 : Step := raw818.supply data818 (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch28))))
def jet819 : Step := raw819.supply data819 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch28))))
def jet820 : Step := raw820.supply data820 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch28))))
def jet821 : Step := raw821.supply data821 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch28))))
def jet825 : Step := raw825.supply data825 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch28))))
def jet828 : Step := raw828.supply data828 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch28))))
def jet829 : Step := raw829.supply data829 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch28)))))
def jet830 : Step := raw830.supply data830 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch28)))))

end
end Ericksen.AppendixJ.Contact
