import AppendixJ.ClaspScalars

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw1 : Step := (.save (.add (.add (.add (.add (.scale w2 (.mul (.x 1) (.x 8))) (.scale w2 (.mul (.x 2) (.x 3)))) (.scale w3 (.mul (.x 3) (.x 6)))) (.scale w1 (.mul (.x 5) (.x 8)))) (.scale w44 (.x 13))))
def data1 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1)]),
   (2,[(2,coef2),(128,coef3),(4097,coef4),(8192,coef5),(262208,coef6),
     (524288,coef7),(16777217,coef8),(16781312,coef9),(33554432,coef10),(1073741825,coef11),
     (1073745920,coef12),(1090519040,coef13),(2147483648,coef14),(68719476737,coef15),(68719480832,coef16),
     (69793218560,coef17)]),
   (3,[(4161,coef18),(8256,coef19),(262272,coef20),(524352,coef21),(16777281,coef18),
     (16781376,w14),(33554496,coef22),(1073741889,coef23),(1073745984,coef24),(1074003969,coef25),
     (1074008064,coef26),(1090519104,coef27),(1090781184,coef28),(2147483712,coef29),(2147745792,coef30),
     (68719476801,coef31),(68719480896,coef32),(68719738881,coef33),(68719742976,coef34),(68736254016,coef35),
     (68736516096,coef36),(69793218624,coef37),(69793480704,coef38),(137438953536,coef39)])]
def raw2 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.mul (.x 0) (.x 0))) (.scale w17 (.mul (.x 2) (.x 2)))) (.scale w5 (.mul (.x 2) (.x 6)))) (.scale w18 (.mul (.x 3) (.x 7)))) (.scale w19 (.mul (.x 4) (.x 4)))) (.scale w20 (.mul (.x 4) (.x 6)))) (.scale w21 (.mul (.x 6) (.x 6)))) (.zero)))
def data2 : Step.Table :=
  [(0,[(0,coef40)]),
   (1,[]),
   (2,[(16777217,coef41),(16781312,w59),(33554432,w62),(1090519040,coef41),(2147483648,w21),
     (69793218560,w5),(137438953472,w17)]),
   (3,[(16777281,coef42),(16781376,coef43),(17039361,coef44),(17043456,coef45),(33554496,coef46),
     (33816576,coef47),(1090519104,coef48),(1090781184,coef49),(68736254016,coef50)])]
def raw3 : Step := (.save (.add (.add (.add (.scale w2 (.mul (.x 0) (.x 7))) (.scale w2 (.mul (.x 1) (.x 6)))) (.scale w0 (.mul (.x 7) (.x 8)))) (.add (.scale w47 (.x 10)) (.scale w1 (.x 14)))))
def data3 : Step.Table :=
  [(0,[]),
   (1,[(1,w47),(4096,coef51),(16777216,coef52),(1073741824,w47)]),
   (2,[(65,coef53),(4160,w33),(266240,coef54),(16777280,coef1),(17039360,coef55),
     (1073741888,coef53),(1074003968,coef56),(68719476800,coef15)])]
def raw4 : Step := (.save (.add (.add (.add (.add (.scale w22 (.mul (.x 0) (.x 4))) (.scale w22 (.mul (.x 1) (.x 7)))) (.scale w0 (.mul (.x 2) (.x 8)))) (.scale w23 (.mul (.x 5) (.x 7)))) (.scale w48 (.x 11))))
def data4 : Step.Table :=
  [(0,[]),
   (1,[(4096,w66),(16777216,w66)]),
   (2,[(16777280,coef57),(68719476800,w44)])]
def raw5 : Step := (.save (.add (.add (.add (.add (.scale w25 (.mul (.x 0) (.x 4))) (.scale w24 (.mul (.x 0) (.x 6)))) (.scale w25 (.mul (.x 1) (.x 7)))) (.scale w26 (.mul (.x 5) (.x 7)))) (.scale w49 (.x 11))))
def data5 : Step.Table :=
  [(0,[]),
   (1,[(4096,w69),(16777216,w69),(1073741824,coef58)]),
   (2,[(16777280,coef59)])]
def raw6 : Step := (.save (.add (.add (.add (.add (.scale w1 (.mul (.x 0) (.x 7))) (.scale w1 (.mul (.x 1) (.x 6)))) (.scale w1 (.mul (.x 3) (.x 8)))) (.scale w1 (.mul (.x 5) (.x 6)))) (.scale w1 (.x 10))))
def data6 : Step.Table :=
  [(0,[]),
   (1,[(1,w1),(4096,coef60),(16777216,coef61),(1073741824,w1)]),
   (2,[(65,coef62),(4160,coef63),(262145,coef64),(266240,coef65),(16777280,coef66),
     (17039360,coef67),(1073741888,coef68),(1074003968,coef69),(68719476800,coef70)])]
def raw7 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.mul (.x 1) (.x 5))) (.scale w28 (.mul (.x 2) (.x 2)))) (.scale w29 (.mul (.x 2) (.x 4)))) (.scale w30 (.mul (.x 2) (.x 6)))) (.scale w31 (.mul (.x 4) (.x 4)))) (.scale w32 (.mul (.x 6) (.x 6)))) (.scale w1 (.mul (.x 8) (.x 8)))) (.zero)))
def data7 : Step.Table :=
  [(0,[]),
   (1,[(64,coef71)]),
   (2,[(2,coef72),(128,coef73),(4097,coef74),(8192,coef75),(262208,coef76),
     (16777217,coef77),(16781312,coef78),(33554432,coef79),(1073741825,coef80),(1073745920,coef81),
     (1090519040,coef82),(2147483648,coef83),(68719480832,coef84),(68736253952,coef52),(69793218560,coef85)]),
   (3,[(66,coef86),(192,coef87),(4161,coef88),(8256,coef89),(262272,coef90),
     (524352,coef91),(16777281,coef92),(16781376,coef93),(33554496,coef94),(1073741889,coef95),
     (1073745984,coef96),(1090519104,coef97),(2147483712,coef98),(68719476801,coef53),(68719480896,coef1),
     (68736254016,w35),(69793218624,coef99)])]
def raw8 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.mul (.x 0) (.x 8))) (.scale w13 (.mul (.x 2) (.x 2)))) (.scale w5 (.mul (.x 2) (.x 4)))) (.scale w14 (.mul (.x 2) (.x 6)))) (.scale w15 (.mul (.x 4) (.x 4)))) (.scale w1 (.mul (.x 5) (.x 5)))) (.scale w16 (.mul (.x 6) (.x 6)))) (.zero)))
def data8 : Step.Table :=
  [(0,[]),
   (1,[(64,coef62)]),
   (2,[(2,coef100),(128,coef101),(4097,coef102),(8192,coef103),(262208,coef104),
     (524288,w46),(16777217,coef105),(16781312,coef106),(33554432,coef107),(1073741825,coef108),
     (1073745920,coef109),(1090519040,coef110),(2147483648,coef111),(68719476737,coef48),(68719480832,coef112),
     (68736253952,coef113),(69793218560,coef42)]),
   (3,[(66,coef114),(192,coef115),(4161,coef116),(8256,coef117),(262272,coef118),
     (16777281,coef119),(16781376,coef120),(33554496,coef121),(1073741889,coef122),(1073745984,coef123),
     (1090519104,coef124),(2147483712,coef125),(68719480896,coef126),(68736254016,coef21),(69793218624,coef127)])]
def raw9 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.mul (.x 1) (.x 1))) (.scale w4 (.mul (.x 2) (.x 2)))) (.scale w5 (.mul (.x 2) (.x 4)))) (.scale w6 (.mul (.x 3) (.x 7)))) (.scale w7 (.mul (.x 4) (.x 4)))) (.scale w8 (.mul (.x 4) (.x 6)))) (.scale w9 (.mul (.x 6) (.x 6)))) (.zero)))
def data9 : Step.Table :=
  [(0,[(0,w1)]),
   (1,[]),
   (2,[(16777217,coef128),(16781312,w65),(33554432,w64),(1090519040,coef128),(2147483648,w9),
     (137438953472,w4)]),
   (3,[(16777281,coef129),(16781376,coef130),(17039361,coef131),(17043456,coef132),(33554496,coef133),
     (33816576,coef134),(1090519104,coef135),(1090781184,coef136),(68736254016,coef137)])]
def raw10 : Step := (.save (.add (.add (.add (.add (.scale w10 (.mul (.x 0) (.x 3))) (.scale w10 (.mul (.x 1) (.x 6)))) (.scale w0 (.mul (.x 2) (.x 5)))) (.scale w10 (.mul (.x 3) (.x 8)))) (.scale w45 (.x 10))))
def data10 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef138),(16777216,coef138)]),
   (2,[(16777280,coef139),(1074003968,coef140),(68719476800,coef141)])]
def raw11 : Step := (.save (.add (.add (.add (.add (.scale w11 (.mul (.x 0) (.x 3))) (.scale w0 (.mul (.x 1) (.x 4)))) (.scale w11 (.mul (.x 1) (.x 6)))) (.scale w11 (.mul (.x 3) (.x 8)))) (.scale w46 (.x 10))))
def data11 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef7),(16777216,coef7)]),
   (2,[(16777280,coef21),(1074003968,coef142)])]
def raw12 : Step := (.save (.add (.add (.scale w0 (.mul (.x 1) (.x 6))) (.scale w0 (.mul (.x 5) (.x 6)))) (.zero)))
def data12 : Step.Table :=
  [(0,[]),
   (1,[(1073741824,w0)]),
   (2,[(1073741888,coef141)])]
def raw13 : Step := (.save (.add (.add (.add (.add (.scale w1 (.mul (.x 0) (.x 5))) (.scale w1 (.mul (.x 2) (.x 7)))) (.scale w3 (.mul (.x 3) (.x 6)))) (.scale w1 (.mul (.x 5) (.x 8)))) (.scale w44 (.x 13))))
def data13 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1)]),
   (2,[(2,coef143),(128,coef144),(4097,coef145),(8192,coef146),(262208,coef147),
     (16777217,coef148),(16781312,coef149),(33554432,coef150),(1073741825,coef151),(1073745920,coef152),
     (1090519040,coef153),(2147483648,coef154),(68719480832,w52),(69793218560,coef17)]),
   (3,[(4161,coef18),(8256,coef19),(262272,coef20),(524352,coef21),(16777281,coef18),
     (16781376,w14),(33554496,coef22),(1073741889,coef23),(1073745984,coef24),(1074003969,coef25),
     (1074008064,coef26),(1090519104,coef27),(1090781184,coef28),(2147483712,coef29),(2147745792,coef30),
     (68719476801,coef155),(68719480896,coef62),(69793218624,coef156)])]
def raw14 : Step := (.save (.add (.zero) (.scale w1 (.x 14))))
def data14 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef53),(4160,coef157),(262145,coef64),(16777280,coef158),(17039360,coef159),
     (1074003968,coef7),(68719476800,coef43)])]
def raw15 : Step := (.save (.add (.add (.mul (.x 0) raw13) (.mul (.x 1) raw7)) (.mul (.x 2) raw14)))
def raw16 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.mul (.x 1) raw8) (.mul (.x 5) raw9))) (.scale w28 (.add (.mul (.x 2) raw10) (.mul (.x 2) raw10)))) (.scale w29 (.add (.mul (.x 2) raw11) (.mul (.x 4) raw10)))) (.scale w30 (.add (.mul (.x 2) raw12) (.mul (.x 6) raw10)))) (.scale w31 (.add (.mul (.x 4) raw11) (.mul (.x 4) raw11)))) (.scale w32 (.add (.mul (.x 6) raw12) (.mul (.x 6) raw12)))) (.scale w1 (.add (.mul (.x 8) raw13) (.mul (.x 8) raw13)))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw1) (.mul (.x 5) raw2))) (.scale w1 (.add (.mul (.x 2) raw3) (.mul (.x 7) raw4)))) (.scale w3 (.add (.mul (.x 3) raw5) (.mul (.x 6) raw6)))) (.scale w1 (.add (.mul (.x 5) raw7) (.mul (.x 8) raw1)))))) (.scale negOne raw15)))
def raw17 : Step := (.save (.scale w55 raw16))
def data17 : Step.Table :=
  [(0,[]),
   (1,[(64,coef58)]),
   (2,[(128,coef1),(4097,coef160),(8192,coef161),(16777217,coef160),(33554432,coef162),
     (1073741825,w24),(1073745920,coef163),(1090519040,coef164),(2147483648,w0)]),
   (3,[(66,coef143),(192,coef165),(4161,coef166),(8256,coef167),(262272,coef168),
     (266241,coef169),(270336,coef163),(524352,coef56),(16777281,coef170),(16781376,coef171),
     (17039361,coef169),(17043456,coef172),(33554496,coef173),(33816576,coef174),(1073741889,coef151),
     (1073745984,coef175),(1074003969,coef176),(1074008064,coef177),(1090519104,coef178),(1090781184,coef179),
     (2147483712,coef180),(2147745792,coef181),(68719476801,coef112),(68719480896,coef182),(68719738881,coef183),
     (68736254016,coef184),(68736516096,coef185),(69793218624,coef186),(69793480704,coef187),(137438953536,coef188)])]
def raw18 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw1) (.mul (.x 5) raw2))) (.scale w1 (.add (.mul (.x 2) raw3) (.mul (.x 7) raw4)))) (.scale w3 (.add (.mul (.x 3) raw5) (.mul (.x 6) raw6)))) (.scale w1 (.add (.mul (.x 5) raw7) (.mul (.x 8) raw1)))) (.scale w44 raw17)))
def data18 : Step.Table :=
  [(0,[]),
   (1,[(64,coef59)]),
   (2,[(2,coef189),(128,coef190),(4097,coef191),(8192,coef192),(262208,w45),
     (524288,w0),(16777217,coef193),(16781312,coef194),(33554432,coef195),(1073741825,coef196),
     (1073745920,coef197),(1090519040,coef198),(2147483648,coef199),(68719476737,w52),(68719480832,coef52),
     (69793218560,w47)]),
   (3,[(192,coef200),(4161,coef201),(8256,coef202),(262272,coef203),(524352,coef141),
     (16777281,coef204),(16781376,coef205),(33554496,coef206),(1073741889,coef207),(1073745984,coef208),
     (1074003969,coef26),(1074008064,coef209),(1090519104,coef210),(1090781184,coef211),(2147483712,coef212),
     (2147745792,coef213),(68719476801,coef214),(68719480896,coef215),(68719738881,coef34),(68736254016,coef216),
     (68736516096,coef217),(69793218624,coef218),(69793480704,coef205),(137438953536,coef219)])]
def raw19 : Step := (.save (.add (.zero) (.scale w1 (.x 9))))
def data19 : Step.Table :=
  [(0,[(0,coef52)]),
   (1,[(262144,w1)]),
   (2,[]),
   (3,[])]
def raw20 : Step := (.save (.add (.add (.add (.add (.add (.scale w0 (.mul (.x 0) (.x 1))) (.scale w1 (.mul (.x 0) (.x 5)))) (.scale w2 (.mul (.x 1) (.x 8)))) (.scale w3 (.mul (.x 3) (.x 6)))) (.scale w1 (.mul (.x 5) (.x 8)))) (.add (.scale w1 (.x 9)) (.scale w44 (.x 13)))))
def data20 : Step.Table :=
  [(0,[(0,coef61)]),
   (1,[(262144,w1)]),
   (2,[(128,coef220),(4097,coef221),(8192,coef222),(262208,coef62),(524288,coef7),
     (16777217,coef221),(16781312,coef223),(33554432,coef59),(1073745920,coef224),(1090519040,coef224),
     (2147483648,coef53),(68719476737,coef112),(68719480832,w47),(69793218560,coef112)]),
   (3,[(4161,coef18),(8256,coef19),(262272,coef20),(524352,coef21),(16777281,coef18),
     (16781376,w14),(33554496,coef22),(1073741889,coef23),(1073745984,coef24),(1074003969,coef25),
     (1074008064,coef26),(1090519104,coef27),(1090781184,coef28),(2147483712,coef29),(2147745792,coef30),
     (68719476801,coef155),(68719480896,coef62),(69793218624,coef156)])]
def raw21 : Step := (.save (.add (.add (.add (.add (.scale w2 (.mul (.x 0) (.x 4))) (.scale w2 (.mul (.x 1) (.x 3)))) (.scale w1 (.mul (.x 4) (.x 8)))) (.scale w1 (.mul (.x 5) (.x 7)))) (.scale w47 (.x 11))))
def data21 : Step.Table :=
  [(0,[]),
   (1,[(1,coef113),(4096,w1),(16777216,w47),(1073741824,coef113)]),
   (2,[(65,w16),(4160,coef225),(262145,coef33),(266240,coef34),(16777280,coef226),
     (17039360,coef36),(1073741888,coef227),(1074003968,coef38),(68719476800,coef39)])]
def raw22 : Step := (.save (.add (.add (.add (.scale w1 (.mul (.x 0) (.x 4))) (.scale w1 (.mul (.x 1) (.x 3)))) (.scale w0 (.mul (.x 3) (.x 5)))) (.add (.scale w1 (.x 11)) (.scale w1 (.x 12)))))
def data22 : Step.Table :=
  [(0,[]),
   (1,[(1,coef205),(4096,w47),(16777216,w1),(1073741824,coef205)]),
   (2,[(65,coef228),(4160,coef229),(262145,coef230),(266240,coef231),(16777280,coef232),
     (17039360,coef233),(1074003968,coef33),(68719476800,coef234)])]
def raw23 : Step := (.save (.add (.zero) (.scale w1 (.x 10))))
def data23 : Step.Table :=
  [(0,[]),
   (1,[(1,w1),(4096,coef60)]),
   (2,[(4160,coef235),(262145,coef64),(266240,coef65),(16777280,coef235),(17039360,coef67),
     (1073741888,coef62),(1074003968,coef69),(68719476800,coef70)])]
def raw24 : Step := (.save (.add (.add (.mul (.x 0) raw20) (.mul (.x 1) raw2)) (.mul (.x 2) raw23)))
def raw25 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw20) (.mul (.x 0) raw20))) (.scale w17 (.add (.mul (.x 2) raw10) (.mul (.x 2) raw10)))) (.scale w5 (.add (.mul (.x 2) raw12) (.mul (.x 6) raw10)))) (.scale w18 (.add (.mul (.x 3) raw21) (.mul (.x 7) raw22)))) (.scale w19 (.add (.mul (.x 4) raw11) (.mul (.x 4) raw11)))) (.scale w20 (.add (.mul (.x 4) raw12) (.mul (.x 6) raw11)))) (.scale w21 (.add (.mul (.x 6) raw12) (.mul (.x 6) raw12)))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.mul (.x 0) raw19) (.mul (.x 1) raw2))) (.scale w1 (.add (.mul (.x 0) raw1) (.mul (.x 5) raw2)))) (.scale w2 (.add (.mul (.x 1) raw7) (.mul (.x 8) raw19)))) (.scale w3 (.add (.mul (.x 3) raw5) (.mul (.x 6) raw6)))) (.scale w1 (.add (.mul (.x 5) raw7) (.mul (.x 8) raw1)))))) (.scale negOne raw24)))
def raw26 : Step := (.save (.add (.scale w1 raw25) (.scale w47 raw16)))
def data26 : Step.Table :=
  [(0,[(0,w26)]),
   (1,[(262144,coef236)]),
   (2,[(2,coef237),(128,coef238),(4097,coef239),(8192,coef240),(262208,coef241),
     (524288,coef217),(16777217,coef242),(16781312,coef243),(33554432,coef244),(1073741825,coef245),
     (1073745920,coef246),(1090519040,coef247),(2147483648,coef248),(68719476737,w52),(68719480832,coef249),
     (68736253952,coef160),(137438953472,coef250)]),
   (3,[(66,coef251),(192,coef252),(4161,coef253),(8256,coef254),(262272,coef255),
     (266241,coef256),(270336,coef257),(524352,coef258),(786432,coef56),(16777281,coef259),
     (16781376,coef260),(17039361,coef261),(17043456,coef262),(33554496,coef263),(33816576,coef264),
     (1073741889,coef265),(1073745984,coef266),(1074003969,coef267),(1074008064,coef268),(1090519104,coef269),
     (1090781184,coef270),(2147483712,coef271),(2147745792,coef272),(68719476801,coef273),(68719480896,coef274),
     (68719738881,coef15),(68719742976,coef275),(68736254016,coef276),(68736516096,coef277),(69793218624,coef278),
     (69793480704,coef279),(137438953536,coef280)])]
def raw27 : Step := (.save (.add (.add (.add (.add (.add (.scale w0 (.add (.mul (.x 0) raw19) (.mul (.x 1) raw2))) (.scale w1 (.add (.mul (.x 0) raw1) (.mul (.x 5) raw2)))) (.scale w2 (.add (.mul (.x 1) raw7) (.mul (.x 8) raw19)))) (.scale w3 (.add (.mul (.x 3) raw5) (.mul (.x 6) raw6)))) (.scale w1 (.add (.mul (.x 5) raw7) (.mul (.x 8) raw1)))) (.add (.scale w1 raw26) (.scale w44 raw17))))
def data27 : Step.Table :=
  [(0,[(0,w69)]),
   (1,[(262144,coef51)]),
   (2,[(2,coef224),(128,coef281),(4097,coef282),(8192,coef283),(262208,w32),
     (524288,coef217),(16777217,coef284),(16781312,coef285),(33554432,coef286),(1073741825,w65),
     (1073745920,coef287),(1090519040,coef288),(2147483648,coef289),(68719476737,w5),(68719480832,coef51),
     (68736253952,coef51),(69793218560,w0),(137438953472,coef290)])]
def raw28 : Step := (.save (.add (.add (.scale w24 (.mul (.x 0) (.x 4))) (.scale w0 (.mul (.x 4) (.x 8)))) (.zero)))
def data28 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[])]
def raw29 : Step := (.save (.add (.add (.scale w38 (.mul (.x 3) (.x 6))) (.scale w24 (.mul (.x 4) (.x 7)))) (.scale w50 (.x 13))))
def data29 : Step.Table :=
  [(0,[]),
   (1,[(64,w50)]),
   (2,[(1073741825,coef291),(1073745920,coef292),(1090519040,w38),(2147483648,coef291)]),
   (3,[(1073741889,coef293),(1073745984,coef294),(1074003969,coef295),(1074008064,coef296),(1090519104,coef297),
     (1090781184,coef298),(2147483712,coef299),(2147745792,coef300),(69793218624,coef301)])]
def raw30 : Step := (.save (.add (.add (.mul (.x 0) raw11) (.mul (.x 1) raw28)) (.mul (.x 2) raw29)))
def raw31 : Step := (.save (.add (.add (.add (.scale w24 (.add (.mul (.x 0) raw11) (.mul (.x 4) raw20))) (.scale w0 (.add (.mul (.x 4) raw13) (.mul (.x 8) raw11)))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.mul (.x 0) raw6) (.mul (.x 3) raw2))) (.scale w0 (.add (.mul (.x 1) raw28) (.mul (.x 4) raw19)))) (.scale w11 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19)))) (.scale w11 (.add (.mul (.x 3) raw7) (.mul (.x 8) raw6)))))) (.scale negOne raw30)))
def data31 : Step.Table :=
  [(0,[]),
   (1,[(1,coef302),(4096,coef303),(16777216,w24),(1073741824,coef7)]),
   (2,[(4160,coef304),(262145,coef305),(266240,coef306),(16777280,coef307),(17039360,coef308),
     (1073741888,coef309),(1074003968,coef310),(68719476800,coef311)])]
def raw32 : Step := (.save (.scale w54 raw31))
def data32 : Step.Table :=
  [(0,[]),
   (1,[(1,coef58),(4096,coef312),(16777216,coef40),(1073741824,coef61)]),
   (2,[(4160,coef313),(262145,coef159),(266240,coef249),(16777280,coef314),(17039360,coef315),
     (1073741888,w32),(1074003968,coef316),(68719476800,coef317)])]
def raw33 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.mul (.x 0) raw6) (.mul (.x 3) raw2))) (.scale w10 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19)))) (.scale w0 (.add (.mul (.x 2) raw1) (.mul (.x 5) raw4)))) (.scale w10 (.add (.mul (.x 3) raw7) (.mul (.x 8) raw6)))) (.scale w45 raw32)))
def data33 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef318),(16777216,coef318)]),
   (2,[(4160,coef319),(16777280,coef320),(1074003968,coef321),(68719476800,coef322)])]
def raw34 : Step := (.save (.add (.add (.scale w0 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19))) (.scale w0 (.add (.mul (.x 5) raw5) (.mul (.x 6) raw1)))) (.zero)))
def data34 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef323),(16777216,coef323),(1073741824,coef249)]),
   (2,[(4160,coef324),(1073741888,coef322),(1074003968,w0)])]
def raw35 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.mul (.x 1) (.x 5))) (.scale w40 (.mul (.x 2) (.x 2)))) (.scale w41 (.mul (.x 2) (.x 4)))) (.scale w42 (.mul (.x 4) (.x 4)))) (.scale w30 (.mul (.x 4) (.x 6)))) (.scale w43 (.mul (.x 6) (.x 6)))) (.scale w2 (.mul (.x 7) (.x 7)))) (.zero)))
def data35 : Step.Table :=
  [(0,[]),
   (1,[(64,coef325)]),
   (2,[(2,coef326),(128,coef327),(4097,coef328),(8192,coef329),(262208,coef330),
     (16777217,coef331),(16781312,coef332),(33554432,coef333),(1073741825,coef334),(1073745920,coef335),
     (1090519040,coef336),(2147483648,coef337),(68719480832,coef59),(68736253952,coef338),(69793218560,coef1),
     (137438953472,w40)]),
   (3,[])]
def raw36 : Step := (.save (.add (.add (.mul (.x 0) raw21) (.mul (.x 1) raw3)) (.mul (.x 2) raw35)))
def raw37 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw21) (.mul (.x 7) raw20))) (.scale w2 (.add (.mul (.x 1) raw12) (.mul (.x 6) raw9)))) (.scale w0 (.add (.mul (.x 7) raw13) (.mul (.x 8) raw21)))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw28) (.mul (.x 4) raw2))) (.scale w2 (.add (.mul (.x 1) raw6) (.mul (.x 3) raw19)))) (.scale w1 (.add (.mul (.x 4) raw7) (.mul (.x 8) raw28)))) (.scale w1 (.add (.mul (.x 5) raw3) (.mul (.x 7) raw1)))))) (.scale negOne raw36)))
def raw38 : Step := (.save (.add (.zero) (.scale w1 (.x 11))))
def data38 : Step.Table :=
  [(0,[]),
   (1,[(4096,w1)]),
   (2,[])]
def raw39 : Step := (.save (.add (.zero) (.scale w1 (.x 12))))
def data39 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4160,coef339),(262145,coef340),(266240,coef306),(16777280,coef341),(17039360,coef176),
     (1073741888,coef342),(1074003968,w46),(68719476800,coef204)])]
def raw40 : Step := (.save (.add (.zero) (.scale w1 (.x 13))))
def data40 : Step.Table :=
  [(0,[]),
   (1,[(64,w1)]),
   (2,[]),
   (3,[])]
def raw41 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.mul (.x 0) (.x 8))) (.scale w34 (.mul (.x 2) (.x 2)))) (.scale w35 (.mul (.x 2) (.x 6)))) (.scale w2 (.mul (.x 3) (.x 3)))) (.scale w36 (.mul (.x 4) (.x 4)))) (.scale w30 (.mul (.x 4) (.x 6)))) (.scale w37 (.mul (.x 6) (.x 6)))) (.zero)))
def data41 : Step.Table :=
  [(0,[]),
   (1,[(64,coef343)]),
   (2,[(2,coef38),(128,coef327),(4097,coef344),(8192,coef345),(262208,coef346),
     (524288,coef347),(16777217,coef348),(16781312,coef349),(33554432,coef350),(1073741825,coef351),
     (1073745920,coef352),(1090519040,coef353),(2147483648,coef354),(68719476737,w44),(68719480832,coef355),
     (68736253952,coef338),(69793218560,coef1),(137438953472,w40)]),
   (3,[(66,coef356),(4161,coef357),(8256,coef358),(262146,coef296),(266241,coef326),
     (270336,coef306),(16777281,coef359),(16781376,coef360),(17039361,coef361),(17043456,coef362),
     (33554496,coef229),(33816576,coef363),(1073741889,coef364),(1073745984,coef365),(1074003969,coef366),
     (1074008064,coef367),(1090519104,coef368),(1090781184,coef369),(2147483712,coef370),(2147745792,coef371),
     (68719476801,coef372),(68719480896,coef373),(68736254016,coef374),(69793218624,coef372)])]
def raw42 : Step := (.save (.add (.add (.mul (.x 3) raw20) (.mul (.x 4) raw2)) (.mul (.x 5) raw23)))
def raw43 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.mul (.x 0) raw38) (.mul (.x 1) raw23))) (.scale w1 (.add (.mul (.x 0) raw39) (.mul (.x 5) raw23)))) (.scale w2 (.add (.mul (.x 1) raw14) (.mul (.x 8) raw38)))) (.scale w3 (.add (.mul (.x 3) raw40) (.mul (.x 6) raw41)))) (.scale w1 (.add (.mul (.x 5) raw14) (.mul (.x 8) raw39)))))) (.scale negOne raw42)))
def data43 : Step.Table :=
  [(0,[]),
   (1,[(1,w47),(4096,coef249),(16777216,coef52),(1073741824,w1)]),
   (2,[(65,coef375),(4160,coef376),(262145,coef377),(266240,coef67),(16777280,coef378),
     (17039360,coef303),(1073741888,coef379),(1074003968,coef56),(68719476800,coef46)])]
def raw44 : Step := (.save (.add (.add (.scale w24 (.mul (.x 2) (.x 3))) (.scale w24 (.mul (.x 2) (.x 7)))) (.zero)))
def data44 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(68719476737,coef7),(68719480832,coef380),(68736253952,coef381),(69793218560,coef7)])]
def raw45 : Step := (.save (.add (.add (.mul (.x 3) raw13) (.mul (.x 4) raw7)) (.mul (.x 5) raw14)))
def raw46 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw39) (.mul (.x 5) raw23))) (.scale w1 (.add (.mul (.x 2) raw35) (.mul (.x 7) raw44)))) (.scale w3 (.add (.mul (.x 3) raw40) (.mul (.x 6) raw41)))) (.scale w1 (.add (.mul (.x 5) raw14) (.mul (.x 8) raw39)))))) (.scale negOne raw45)))
def data46 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef375),(4160,coef382),(262145,coef383),(266240,coef169),(16777280,coef378),
     (17039360,coef217),(1073741888,coef384),(1074003968,coef56),(68719476800,coef385)])]
def raw47 : Step := (.save (.add (.add (.add (.scale w47 raw37) (.scale w47 raw43)) (.scale w1 raw46)) (.scale w1 (.x 15))))
def data47 : Step.Table :=
  [(0,[]),
   (1,[(1,w1),(16777216,coef52),(1073741824,w1)]),
   (2,[(4160,coef1),(17039360,w1)])]
def raw48 : Step := (.save (.add (.add (.mul (.x 0) raw22) (.mul (.x 1) raw6)) (.mul (.x 2) raw41)))
def raw49 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw21) (.mul (.x 7) raw20))) (.scale w1 (.add (.mul (.x 1) raw12) (.mul (.x 6) raw9)))) (.scale w1 (.add (.mul (.x 3) raw13) (.mul (.x 8) raw22)))) (.scale w1 (.add (.mul (.x 5) raw12) (.mul (.x 6) raw8)))) (.scale negOne (.add (.add (.scale w1 (.add (.mul (.x 0) raw28) (.mul (.x 4) raw2))) (.scale w1 (.add (.mul (.x 1) raw6) (.mul (.x 3) raw19)))) (.scale w0 (.add (.mul (.x 3) raw1) (.mul (.x 5) raw6)))))) (.scale negOne raw48)))
def raw50 : Step := (.save (.add (.add (.add (.scale w1 raw49) (.scale w1 raw37)) (.scale w47 raw46)) (.scale w44 (.x 16))))
def data50 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef62),(4160,coef386),(262145,coef387),(266240,coef388),(16777280,coef389),
     (17039360,coef217),(1073741888,coef273),(1074003968,coef56),(68719476800,coef43)])]
def raw51 : Step := (.save (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw28) (.mul (.x 4) raw2))) (.scale w1 (.add (.mul (.x 1) raw6) (.mul (.x 3) raw19)))) (.scale w0 (.add (.mul (.x 3) raw1) (.mul (.x 5) raw6)))) (.add (.scale w1 raw47) (.scale w1 raw50))))
def data51 : Step.Table :=
  [(0,[]),
   (1,[(1,coef65),(4096,coef390),(16777216,coef52),(1073741824,coef65)]),
   (2,[(65,coef391),(4160,coef392),(262145,coef377),(266240,coef393),(16777280,coef394),
     (17039360,coef395),(1073741888,coef91),(1074003968,coef176),(68719476800,coef385)])]
def raw52 : Step := (.save (.add (.add (.add (.add (.scale w11 (.add (.mul (.x 0) raw6) (.mul (.x 3) raw2))) (.scale w0 (.add (.mul (.x 1) raw28) (.mul (.x 4) raw19)))) (.scale w11 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19)))) (.scale w11 (.add (.mul (.x 3) raw7) (.mul (.x 8) raw6)))) (.scale w46 raw32)))
def data52 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef217),(16777216,coef217)]),
   (2,[(4160,coef396),(16777280,coef141),(1074003968,coef326),(68719476800,coef397)])]
def raw53 : Step := (.save (.add (.add (.scale w38 (.add (.mul (.x 3) raw5) (.mul (.x 6) raw6))) (.scale w24 (.add (.mul (.x 4) raw3) (.mul (.x 7) raw28)))) (.scale w50 raw17)))
def data53 : Step.Table :=
  [(0,[]),
   (1,[(64,coef7)]),
   (2,[(128,w16),(16781312,coef381),(33554432,coef381),(1073741825,coef398),(1073745920,coef181),
     (1090519040,coef176),(2147483648,coef399)]),
   (3,[(66,coef400),(192,coef401),(4161,coef402),(8256,coef403),(262272,coef404),
     (524352,coef291),(16777281,coef405),(16781376,coef406),(33554496,coef407),(1073741889,coef408),
     (1073745984,coef409),(1074003969,coef410),(1074008064,coef369),(1090519104,coef411),(1090781184,coef412),
     (2147483712,coef413),(2147745792,coef414),(68719476801,coef415),(68719480896,coef416),(68719738881,coef417),
     (68736254016,coef418),(68736516096,coef419),(69793218624,coef420),(69793480704,coef421),(137438953536,coef422)])]
def raw54 : Step := (.save (.add (.zero) (.scale w1 raw32)))
def data54 : Step.Table :=
  [(0,[]),
   (1,[(1,coef58),(4096,coef312),(16777216,coef40),(1073741824,coef61)]),
   (2,[(4160,coef313),(262145,coef159),(266240,coef249),(16777280,coef314),(17039360,coef315),
     (1073741888,w32),(1074003968,coef316),(68719476800,coef317)])]
def raw55 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.mul (.x 0) raw7) (.mul (.x 8) raw2))) (.scale w34 (.add (.mul (.x 2) raw4) (.mul (.x 2) raw4)))) (.scale w35 (.add (.mul (.x 2) raw5) (.mul (.x 6) raw4)))) (.scale w2 (.add (.mul (.x 3) raw6) (.mul (.x 3) raw6)))) (.scale w36 (.add (.mul (.x 4) raw28) (.mul (.x 4) raw28)))) (.scale w30 (.add (.mul (.x 4) raw5) (.mul (.x 6) raw28)))) (.scale w37 (.add (.mul (.x 6) raw5) (.mul (.x 6) raw5)))) (.zero)))
def data55 : Step.Table :=
  [(0,[]),
   (1,[(64,coef423)]),
   (2,[(2,coef7),(128,coef424),(4097,coef425),(8192,coef426),(262208,coef325),
     (524288,coef138),(16777217,coef427),(33554432,coef428),(1073741825,coef429),(1073745920,coef430),
     (1090519040,coef431),(2147483648,coef432),(68719476737,coef59),(68719480832,coef433)]),
   (3,[(66,coef434),(192,coef435),(4161,coef436),(8256,coef437),(262146,coef369),
     (262272,coef438),(266241,coef439),(270336,coef440),(524352,coef441),(16777281,coef442),
     (16781376,coef443),(17039361,coef444),(17043456,coef445),(33554496,coef446),(1073741889,coef357),
     (1073745984,coef447),(1074003969,coef326),(1074008064,coef448),(1090519104,coef449),(1090781184,coef450),
     (2147483712,coef451),(2147745792,coef452),(68719476801,coef453),(68719480896,coef454),(68736254016,coef57),
     (69793218624,coef453),(137438953536,coef455)])]
def raw56 : Step := (.save (.add (.zero) (.scale w1 raw47)))
def data56 : Step.Table :=
  [(0,[]),
   (1,[(1,w1),(16777216,coef52),(1073741824,w1)]),
   (2,[(4160,coef1),(17039360,w1)])]
def raw57 : Step := (.save (.add (.zero) (.scale w1 raw50)))
def data57 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef62),(4160,coef386),(262145,coef387),(266240,coef388),(16777280,coef389),
     (17039360,coef217),(1073741888,coef273),(1074003968,coef56),(68719476800,coef43)])]
def raw58 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 0) raw3) (.mul (.x 7) raw2))) (.scale w1 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19)))) (.scale w1 (.add (.mul (.x 3) raw7) (.mul (.x 8) raw6)))) (.scale w1 (.add (.mul (.x 5) raw5) (.mul (.x 6) raw1)))) (.scale w1 raw32)))
def data58 : Step.Table :=
  [(0,[]),
   (1,[(1,coef51),(4096,coef456),(16777216,coef457),(1073741824,coef51)]),
   (2,[(65,w32),(4160,coef458),(262145,coef159),(266240,coef459),(16777280,coef313),
     (17039360,coef460),(1073741888,coef461),(1074003968,coef462),(68719476800,coef463)])]
def raw59 : Step := (.save (.add (.add (.add (.mul (.x 3) raw51) (.mul raw22 raw6)) (.add (.mul (.x 4) raw58) (.mul raw6 raw28))) (.add (.mul (.x 5) raw55) (.mul raw41 raw1))))
def raw60 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) raw18) (.mul raw13 raw2)) (.add (.mul (.x 8) raw27) (.mul raw20 raw7)))) (.scale w34 (.add (.add (.mul (.x 2) raw33) (.mul raw10 raw4)) (.add (.mul (.x 2) raw33) (.mul raw10 raw4))))) (.scale w35 (.add (.add (.mul (.x 2) raw34) (.mul raw12 raw4)) (.add (.mul (.x 6) raw33) (.mul raw10 raw5))))) (.scale w2 (.add (.add (.mul (.x 3) raw51) (.mul raw22 raw6)) (.add (.mul (.x 3) raw51) (.mul raw22 raw6))))) (.scale w36 (.add (.add (.mul (.x 4) raw52) (.mul raw11 raw28)) (.add (.mul (.x 4) raw52) (.mul raw11 raw28))))) (.scale w30 (.add (.add (.mul (.x 4) raw34) (.mul raw12 raw28)) (.add (.mul (.x 6) raw52) (.mul raw11 raw5))))) (.scale w37 (.add (.add (.mul (.x 6) raw34) (.mul raw12 raw5)) (.add (.mul (.x 6) raw34) (.mul raw12 raw5))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.mul (.x 0) raw53) (.mul raw29 raw2)) (.add (.mul (.x 4) raw54) (.mul raw23 raw28)))) (.scale w1 (.add (.add (.mul (.x 1) raw55) (.mul raw41 raw19)) (.add (.mul (.x 3) raw56) (.mul raw38 raw6))))) (.scale w0 (.add (.add (.mul (.x 3) raw57) (.mul raw39 raw6)) (.add (.mul (.x 5) raw55) (.mul raw41 raw1))))))) (.scale negOne raw59)))
def raw61 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.mul (.x 0) raw7) (.mul (.x 8) raw2))) (.scale w13 (.add (.mul (.x 2) raw4) (.mul (.x 2) raw4)))) (.scale w5 (.add (.mul (.x 2) raw28) (.mul (.x 4) raw4)))) (.scale w14 (.add (.mul (.x 2) raw5) (.mul (.x 6) raw4)))) (.scale w15 (.add (.mul (.x 4) raw28) (.mul (.x 4) raw28)))) (.scale w1 (.add (.mul (.x 5) raw1) (.mul (.x 5) raw1)))) (.scale w16 (.add (.mul (.x 6) raw5) (.mul (.x 6) raw5)))) (.zero)))
def data61 : Step.Table :=
  [(0,[]),
   (1,[(64,w44)]),
   (2,[(128,coef464),(4097,coef465),(8192,coef188),(262208,coef53),(524288,coef56),
     (16777217,coef465),(16781312,coef466),(33554432,coef355),(1073741825,coef91),(1073745920,coef467),
     (1090519040,coef468),(2147483648,coef91),(68719476737,coef15),(68736253952,w47)]),
   (3,[(66,coef469),(192,coef470),(4161,coef471),(8256,coef472),(262272,coef473),
     (16777281,coef474),(16781376,coef475),(33554496,coef476),(1073741889,coef477),(1073745984,coef478),
     (1090519104,coef479),(2147483712,coef480),(68719476801,coef227),(68719480896,coef481),(68736254016,coef62),
     (69793218624,w16),(137438953536,coef482)])]
def raw62 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 1) raw19) (.mul (.x 1) raw19))) (.scale w4 (.add (.mul (.x 2) raw4) (.mul (.x 2) raw4)))) (.scale w5 (.add (.mul (.x 2) raw28) (.mul (.x 4) raw4)))) (.scale w6 (.add (.mul (.x 3) raw3) (.mul (.x 7) raw6)))) (.scale w7 (.add (.mul (.x 4) raw28) (.mul (.x 4) raw28)))) (.scale w8 (.add (.mul (.x 4) raw5) (.mul (.x 6) raw28)))) (.scale w9 (.add (.mul (.x 6) raw5) (.mul (.x 6) raw5)))) (.zero)))
def data62 : Step.Table :=
  [(0,[(0,coef58)]),
   (1,[(262144,w0)]),
   (2,[(2,coef483),(4097,coef484),(8192,coef485),(16777217,w64),(16781312,coef466),
     (1073741825,coef486),(1073745920,coef487),(1090519040,w68),(2147483648,coef486),(68719480832,coef65),
     (68736253952,coef65)]),
   (3,[(66,coef488),(4161,coef489),(8256,coef490),(262146,coef491),(266241,coef132),
     (270336,coef492),(16777281,coef493),(16781376,coef494),(17039361,coef495),(17043456,coef496),
     (33554496,coef497),(33816576,coef498),(1073741889,coef499),(1073745984,coef500),(1074003969,coef501),
     (1074008064,coef502),(1090519104,coef503),(1090781184,coef504),(2147483712,coef505),(2147745792,coef506),
     (68719476801,coef507),(68719480896,coef508),(68736254016,coef509),(69793218624,coef507),(137438953536,w43)])]
def raw63 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw28) (.mul (.x 4) raw2))) (.scale w2 (.add (.mul (.x 1) raw6) (.mul (.x 3) raw19)))) (.scale w1 (.add (.mul (.x 4) raw7) (.mul (.x 8) raw28)))) (.scale w1 (.add (.mul (.x 5) raw3) (.mul (.x 7) raw1)))) (.scale w47 raw47)))
def data63 : Step.Table :=
  [(0,[]),
   (1,[(1,coef54),(4096,coef236),(16777216,coef61),(1073741824,coef54)]),
   (2,[(65,coef510),(4160,coef511),(262145,coef512),(266240,coef381),(16777280,coef513),
     (17039360,coef514),(1073741888,coef375),(1074003968,coef515),(68719476800,coef325)])]
def raw64 : Step := (.save (.add (.add (.mul (.x 6) raw13) (.mul (.x 7) raw7)) (.mul (.x 8) raw14)))
def raw65 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.mul (.x 1) raw39) (.mul (.x 5) raw38))) (.scale w28 (.add (.mul (.x 2) raw44) (.mul (.x 2) raw44)))) (.scale w29 (.add (.mul (.x 2) raw29) (.mul (.x 4) raw44)))) (.scale w30 (.add (.mul (.x 2) raw40) (.mul (.x 6) raw44)))) (.scale w31 (.add (.mul (.x 4) raw29) (.mul (.x 4) raw29)))) (.scale w32 (.add (.mul (.x 6) raw40) (.mul (.x 6) raw40)))) (.scale w1 (.add (.mul (.x 8) raw14) (.mul (.x 8) raw14)))))) (.scale negOne raw64)))
def raw66 : Step := (.save (.scale w47 raw65))
def data66 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4160,coef516),(262145,coef517),(266240,coef163),(16777280,coef518),(17039360,coef519),
     (1073741888,w32),(1074003968,w0),(68719476800,coef520)])]
def raw67 : Step := (.save (.add (.zero) (.scale w1 raw66)))
def data67 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4160,coef516),(262145,coef517),(266240,coef163),(16777280,coef518),(17039360,coef519),
     (1073741888,w32),(1074003968,w0),(68719476800,coef520)])]
def raw68 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.mul (.x 1) raw1) (.mul (.x 5) raw19))) (.scale w40 (.add (.mul (.x 2) raw4) (.mul (.x 2) raw4)))) (.scale w41 (.add (.mul (.x 2) raw28) (.mul (.x 4) raw4)))) (.scale w42 (.add (.mul (.x 4) raw28) (.mul (.x 4) raw28)))) (.scale w30 (.add (.mul (.x 4) raw5) (.mul (.x 6) raw28)))) (.scale w43 (.add (.mul (.x 6) raw5) (.mul (.x 6) raw5)))) (.scale w2 (.add (.mul (.x 7) raw3) (.mul (.x 7) raw3)))) (.zero)))
def data68 : Step.Table :=
  [(0,[]),
   (1,[(64,coef521)]),
   (2,[(2,coef306),(128,coef522),(4097,coef523),(8192,coef524),(262208,coef525),
     (524288,coef138),(16777217,coef526),(16781312,coef527),(33554432,coef528),(1073741825,coef529),
     (1073745920,coef530),(1090519040,coef531),(2147483648,coef532),(68719476737,coef355),(68719480832,w39)]),
   (3,[(4161,coef32),(8256,coef63),(262146,coef326),(262272,coef533),(266241,coef328),
     (270336,coef329),(524352,coef534),(16777281,coef535),(16781376,coef536),(17039361,coef331),
     (17043456,coef537),(33554496,coef216),(33816576,coef538),(1073741889,coef539),(1073745984,coef540),
     (1074003969,coef541),(1074008064,coef542),(1090519104,coef543),(1090781184,coef544),(2147483712,coef545),
     (2147745792,coef546),(68719476801,coef547),(68719480896,coef548),(68719738881,coef549),(68719742976,coef550),
     (68736254016,coef551),(68736516096,coef552),(69793218624,coef553),(69793480704,coef554),(137438953536,coef555)])]
def raw69 : Step := (.save (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw3) (.mul (.x 7) raw2))) (.scale w2 (.add (.mul (.x 1) raw5) (.mul (.x 6) raw19)))) (.scale w0 (.add (.mul (.x 7) raw7) (.mul (.x 8) raw3)))) (.add (.scale w47 raw32) (.scale w1 raw66))))
def data69 : Step.Table :=
  [(0,[]),
   (1,[(1,coef60),(4096,coef556),(16777216,coef557),(1073741824,coef60)]),
   (2,[(65,coef558),(4160,coef559),(262145,coef560),(266240,coef51),(16777280,coef561),
     (17039360,coef562),(1073741888,coef558),(1074003968,coef563),(68719476800,coef564)])]
def raw70 : Step := (.save (.add (.add (.add (.mul (.x 3) raw63) (.mul raw21 raw6)) (.add (.mul (.x 4) raw69) (.mul raw3 raw28))) (.add (.mul (.x 5) raw68) (.mul raw35 raw1))))
def raw71 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) raw61) (.mul raw8 raw19)) (.add (.mul (.x 5) raw62) (.mul raw9 raw1)))) (.scale w40 (.add (.add (.mul (.x 2) raw33) (.mul raw10 raw4)) (.add (.mul (.x 2) raw33) (.mul raw10 raw4))))) (.scale w41 (.add (.add (.mul (.x 2) raw52) (.mul raw11 raw4)) (.add (.mul (.x 4) raw33) (.mul raw10 raw28))))) (.scale w42 (.add (.add (.mul (.x 4) raw52) (.mul raw11 raw28)) (.add (.mul (.x 4) raw52) (.mul raw11 raw28))))) (.scale w30 (.add (.add (.mul (.x 4) raw34) (.mul raw12 raw28)) (.add (.mul (.x 6) raw52) (.mul raw11 raw5))))) (.scale w43 (.add (.add (.mul (.x 6) raw34) (.mul raw12 raw5)) (.add (.mul (.x 6) raw34) (.mul raw12 raw5))))) (.scale w2 (.add (.add (.mul (.x 7) raw63) (.mul raw21 raw3)) (.add (.mul (.x 7) raw63) (.mul raw21 raw3))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) raw53) (.mul raw29 raw2)) (.add (.mul (.x 4) raw54) (.mul raw23 raw28)))) (.scale w2 (.add (.add (.mul (.x 1) raw55) (.mul raw41 raw19)) (.add (.mul (.x 3) raw56) (.mul raw38 raw6))))) (.scale w1 (.add (.add (.mul (.x 4) raw67) (.mul raw14 raw28)) (.add (.mul (.x 8) raw53) (.mul raw29 raw7))))) (.scale w1 (.add (.add (.mul (.x 5) raw68) (.mul raw35 raw1)) (.add (.mul (.x 7) raw57) (.mul raw39 raw3))))))) (.scale negOne raw70)))
def data71 : Step.Table :=
  [(0,[]),
   (1,[(64,coef565)]),
   (2,[(2,coef439),(128,coef566),(4097,coef567),(8192,coef568),(262208,coef569),
     (524288,coef138),(16777217,coef570),(16781312,coef571),(33554432,coef572),(1073741825,coef573),
     (1073745920,coef574),(1090519040,coef575),(2147483648,coef576),(68719476737,coef355),(68719480832,coef577),
     (68736253952,w39),(69793218560,coef71),(137438953472,coef578)]),
   (3,[(66,coef579),(192,coef580),(4161,coef581),(8256,coef582),(262146,coef583),
     (262272,coef584),(266241,coef585),(270336,coef586),(524352,coef587),(16777281,coef588),
     (16781376,coef589),(17039361,coef590),(17043456,coef591),(33554496,coef592),(33816576,coef593),
     (1073741889,coef594),(1073745984,coef595),(1074003969,coef596),(1074008064,coef597),(1090519104,coef598),
     (1090781184,coef599),(2147483712,coef600),(2147745792,coef601),(68719476801,coef602),(68719480896,coef603),
     (68719738881,coef604),(68719742976,coef138),(68736254016,coef605),(68736516096,coef606),(69793218624,coef607),
     (69793480704,coef608),(137438953536,coef609),(137439215616,w40)])]
def raw72 : Step := (.save (.add (.scale w1 raw60) (.scale w1 raw71)))
def data72 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef611),(4097,coef612),(8192,coef613),(262208,coef614),
     (524288,coef615),(16777217,coef616),(16781312,coef617),(33554432,coef618),(1073741825,coef619),
     (1073745920,coef620),(1090519040,coef621),(2147483648,coef622)]),
   (3,[(66,coef623),(192,coef624),(4161,coef625),(8256,coef626),(262146,coef627),
     (262272,coef628),(266241,coef629),(270336,coef630),(524352,coef631),(786432,coef632),
     (16777281,coef633),(16781376,coef634),(17039361,coef635),(17043456,coef636),(33554496,coef637),
     (33816576,coef638),(1073741889,coef639),(1073745984,coef640),(1074003969,coef641),(1074008064,coef642),
     (1090519104,coef643),(1090781184,coef644),(2147483712,coef645),(2147745792,coef646),(68719476801,coef647),
     (68719480896,coef648),(68719738881,coef347),(68719742976,coef59),(68736254016,coef113),(68736516096,coef649),
     (69793218624,coef650),(69793480704,coef651),(137438953536,coef652)])]
def raw73 : Step := (.wrap (.add (.zero) (.scale w1 raw72)))
def data73 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef611),(4097,coef612),(8192,coef613),(262208,coef614),
     (524288,coef615),(16777217,coef616),(16781312,coef617),(33554432,coef618),(1073741825,coef619),
     (1073745920,coef620),(1090519040,coef621),(2147483648,coef622)]),
   (3,[(66,coef623),(192,coef624),(4161,coef625),(8256,coef626),(262146,coef627),
     (262272,coef628),(266241,coef629),(270336,coef630),(524352,coef631),(786432,coef632),
     (16777281,coef633),(16781376,coef634),(17039361,coef635),(17043456,coef636),(33554496,coef637),
     (33816576,coef638),(1073741889,coef639),(1073745984,coef640),(1074003969,coef641),(1074008064,coef642),
     (1090519104,coef643),(1090781184,coef644),(2147483712,coef645),(2147745792,coef646),(68719476801,coef647),
     (68719480896,coef648),(68719738881,coef347),(68719742976,coef59),(68736254016,coef113),(68736516096,coef649),
     (69793218624,coef650),(69793480704,coef651),(137438953536,coef652)])]
def raw74 : Step := (.save (.add (.add (.mul (.x 3) raw22) (.mul (.x 4) raw6)) (.mul (.x 5) raw41)))
def raw75 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.mul (.x 0) raw13) (.mul (.x 8) raw20))) (.scale w34 (.add (.mul (.x 2) raw10) (.mul (.x 2) raw10)))) (.scale w35 (.add (.mul (.x 2) raw12) (.mul (.x 6) raw10)))) (.scale w2 (.add (.mul (.x 3) raw22) (.mul (.x 3) raw22)))) (.scale w36 (.add (.mul (.x 4) raw11) (.mul (.x 4) raw11)))) (.scale w30 (.add (.mul (.x 4) raw12) (.mul (.x 6) raw11)))) (.scale w37 (.add (.mul (.x 6) raw12) (.mul (.x 6) raw12)))) (.scale negOne (.add (.add (.scale w1 (.add (.mul (.x 0) raw29) (.mul (.x 4) raw23))) (.scale w1 (.add (.mul (.x 1) raw41) (.mul (.x 3) raw38)))) (.scale w0 (.add (.mul (.x 3) raw39) (.mul (.x 5) raw41)))))) (.scale negOne raw74)))
def raw76 : Step := (.save (.add (.add (.mul (.x 3) raw21) (.mul (.x 4) raw3)) (.mul (.x 5) raw35)))
def raw77 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.mul (.x 1) raw8) (.mul (.x 5) raw9))) (.scale w40 (.add (.mul (.x 2) raw10) (.mul (.x 2) raw10)))) (.scale w41 (.add (.mul (.x 2) raw11) (.mul (.x 4) raw10)))) (.scale w42 (.add (.mul (.x 4) raw11) (.mul (.x 4) raw11)))) (.scale w30 (.add (.mul (.x 4) raw12) (.mul (.x 6) raw11)))) (.scale w43 (.add (.mul (.x 6) raw12) (.mul (.x 6) raw12)))) (.scale w2 (.add (.mul (.x 7) raw21) (.mul (.x 7) raw21)))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.mul (.x 0) raw29) (.mul (.x 4) raw23))) (.scale w2 (.add (.mul (.x 1) raw41) (.mul (.x 3) raw38)))) (.scale w1 (.add (.mul (.x 4) raw14) (.mul (.x 8) raw29)))) (.scale w1 (.add (.mul (.x 5) raw35) (.mul (.x 7) raw39)))))) (.scale negOne raw76)))
def data77 : Step.Table :=
  [(0,[]),
   (1,[(64,coef653)]),
   (2,[(2,coef326),(128,coef654),(4097,coef655),(8192,coef656),(262208,coef330),
     (16777217,coef657),(16781312,coef332),(33554432,coef658),(1073741825,coef659),(1073745920,coef660),
     (1090519040,coef661),(2147483648,coef337),(68719480832,coef59),(68736253952,coef338),(69793218560,coef1),
     (137438953472,w40)]),
   (3,[(66,coef662),(192,coef663),(4161,coef664),(8256,coef665),(262272,coef666),
     (266241,coef326),(270336,coef181),(524352,coef142),(16777281,coef667),(16781376,coef668),
     (17039361,coef669),(17043456,coef670),(33554496,coef671),(33816576,coef672),(1073741889,coef673),
     (1073745984,coef674),(1074003969,coef675),(1074008064,coef398),(1090519104,coef676),(1090781184,coef677),
     (2147483712,coef678),(2147745792,coef679),(68719476801,coef415),(68719480896,coef680),(68736254016,coef681),
     (69793218624,coef682),(137438953536,coef683)])]
def raw78 : Step := (.save (.add (.scale w1 raw75) (.scale w1 raw77)))
def data78 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef677),(128,coef684),(4097,coef685),(8192,coef686),(262208,coef687),
     (16777217,coef688),(16781312,coef689),(33554432,coef690),(1073741825,coef677),(1073745920,coef691),
     (1090519040,coef692),(2147483648,coef693)]),
   (3,[(66,coef694),(192,coef695),(4161,coef696),(8256,coef697),(262146,coef698),
     (262272,coef699),(266241,coef700),(270336,coef701),(524352,coef702),(786432,coef140),
     (16777281,coef703),(16781376,coef704),(17039361,coef705),(17043456,coef706),(33554496,coef707),
     (33816576,coef708),(1073741889,coef709),(1073745984,coef710),(1074003969,coef711),(1074008064,coef712),
     (1090519104,coef713),(1090781184,coef714),(2147483712,coef715),(2147745792,coef716),(68719476801,coef717),
     (68719480896,coef718),(68719738881,coef719),(68719742976,w44),(68736254016,coef720),(68736516096,coef721),
     (69793218624,coef722),(69793480704,coef62)])]
def raw79 : Step := (.wrap (.add (.zero) (.scale w1 raw78)))
def data79 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef677),(128,coef684),(4097,coef685),(8192,coef686),(262208,coef687),
     (16777217,coef688),(16781312,coef689),(33554432,coef690),(1073741825,coef677),(1073745920,coef691),
     (1090519040,coef692),(2147483648,coef693)]),
   (3,[(66,coef694),(192,coef695),(4161,coef696),(8256,coef697),(262146,coef698),
     (262272,coef699),(266241,coef700),(270336,coef701),(524352,coef702),(786432,coef140),
     (16777281,coef703),(16781376,coef704),(17039361,coef705),(17043456,coef706),(33554496,coef707),
     (33816576,coef708),(1073741889,coef709),(1073745984,coef710),(1074003969,coef711),(1074008064,coef712),
     (1090519104,coef713),(1090781184,coef714),(2147483712,coef715),(2147745792,coef716),(68719476801,coef717),
     (68719480896,coef718),(68719738881,coef719),(68719742976,w44),(68736254016,coef720),(68736516096,coef721),
     (69793218624,coef722),(69793480704,coef62)])]
def raw80 : Step := (.wrap (.add (.zero) (.scale w1 raw17)))
def data80 : Step.Table :=
  [(0,[]),
   (1,[(64,coef58)]),
   (2,[(128,coef1),(4097,coef160),(8192,coef161),(16777217,coef160),(33554432,coef162),
     (1073741825,w24),(1073745920,coef163),(1090519040,coef164),(2147483648,w0)]),
   (3,[(66,coef143),(192,coef165),(4161,coef166),(8256,coef167),(262272,coef168),
     (266241,coef169),(270336,coef163),(524352,coef56),(16777281,coef170),(16781376,coef171),
     (17039361,coef169),(17043456,coef172),(33554496,coef173),(33816576,coef174),(1073741889,coef151),
     (1073745984,coef175),(1074003969,coef176),(1074008064,coef177),(1090519104,coef178),(1090781184,coef179),
     (2147483712,coef180),(2147745792,coef181),(68719476801,coef112),(68719480896,coef182),(68719738881,coef183),
     (68736254016,coef184),(68736516096,coef185),(69793218624,coef186),(69793480704,coef187),(137438953536,coef188)])]
def raw81 : Step := (.wrap (.add (.add (.scale w24 (.add (.mul (.x 2) raw6) (.mul (.x 3) raw4))) (.scale w24 (.add (.mul (.x 2) raw3) (.mul (.x 7) raw4)))) (.zero)))
def data81 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4097,coef723),(8192,coef724),(16777217,coef723),(33554432,coef725),(1073745920,coef723),
     (1090519040,coef723)])]
def raw82 : Step := (.wrap (.add (.add (.add (.add (.scale w22 (.add (.mul (.x 0) raw28) (.mul (.x 4) raw2))) (.scale w22 (.add (.mul (.x 1) raw3) (.mul (.x 7) raw19)))) (.scale w0 (.add (.mul (.x 2) raw7) (.mul (.x 8) raw4)))) (.scale w23 (.add (.mul (.x 5) raw3) (.mul (.x 7) raw1)))) (.scale w48 raw47)))
def data82 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef726),(16777216,coef726)]),
   (2,[(4160,coef727),(266240,coef728),(16777280,coef423),(17039360,coef728),(1074003968,coef615),
     (68719476800,coef282)])]

theorem batch01 :
    (((((raw1.verify data1 &&
    (raw2.verify data2 &&
    raw3.verify data3)) &&
    ((raw4.verify data4 &&
    raw5.verify data5) &&
    (raw6.verify data6 &&
    raw7.verify data7))) &&
    (((raw8.verify data8 &&
    raw9.verify data9) &&
    (raw10.verify data10 &&
    raw11.verify data11)) &&
    ((raw12.verify data12 &&
    raw13.verify data13) &&
    (raw14.verify data14 &&
    raw17.verify data17)))) &&
    ((((raw18.verify data18 &&
    raw19.verify data19) &&
    (raw20.verify data20 &&
    raw21.verify data21)) &&
    ((raw22.verify data22 &&
    raw23.verify data23) &&
    (raw26.verify data26 &&
    raw27.verify data27))) &&
    (((raw28.verify data28 &&
    raw29.verify data29) &&
    (raw31.verify data31 &&
    raw32.verify data32)) &&
    ((raw33.verify data33 &&
    raw34.verify data34) &&
    (raw35.verify data35 &&
    raw38.verify data38))))) &&
    (((((raw39.verify data39 &&
    raw40.verify data40) &&
    (raw41.verify data41 &&
    raw43.verify data43)) &&
    ((raw44.verify data44 &&
    raw46.verify data46) &&
    (raw47.verify data47 &&
    raw50.verify data50))) &&
    (((raw51.verify data51 &&
    raw52.verify data52) &&
    (raw53.verify data53 &&
    raw54.verify data54)) &&
    ((raw55.verify data55 &&
    raw56.verify data56) &&
    (raw57.verify data57 &&
    raw58.verify data58)))) &&
    ((((raw61.verify data61 &&
    raw62.verify data62) &&
    (raw63.verify data63 &&
    raw66.verify data66)) &&
    ((raw67.verify data67 &&
    raw68.verify data68) &&
    (raw69.verify data69 &&
    raw71.verify data71))) &&
    (((raw72.verify data72 &&
    raw73.verify data73) &&
    (raw77.verify data77 &&
    raw78.verify data78)) &&
    ((raw79.verify data79 &&
    raw80.verify data80) &&
    (raw81.verify data81 &&
    raw82.verify data82)))))) = true := by
  decide +kernel

def jet1 : Step := raw1.supply data1 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch01)))))
def jet2 : Step := raw2.supply data2 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet3 : Step := raw3.supply data3 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet4 : Step := raw4.supply data4 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet5 : Step := raw5.supply data5 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet6 : Step := raw6.supply data6 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet7 : Step := raw7.supply data7 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch01))))))
def jet8 : Step := raw8.supply data8 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet9 : Step := raw9.supply data9 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet10 : Step := raw10.supply data10 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet11 : Step := raw11.supply data11 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet12 : Step := raw12.supply data12 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet13 : Step := raw13.supply data13 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet14 : Step := raw14.supply data14 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet17 : Step := raw17.supply data17 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch01))))))
def jet18 : Step := raw18.supply data18 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet19 : Step := raw19.supply data19 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet20 : Step := raw20.supply data20 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet21 : Step := raw21.supply data21 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet22 : Step := raw22.supply data22 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet23 : Step := raw23.supply data23 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet26 : Step := raw26.supply data26 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet27 : Step := raw27.supply data27 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch01))))))
def jet28 : Step := raw28.supply data28 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet29 : Step := raw29.supply data29 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet31 : Step := raw31.supply data31 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet32 : Step := raw32.supply data32 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet33 : Step := raw33.supply data33 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet34 : Step := raw34.supply data34 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet35 : Step := raw35.supply data35 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet38 : Step := raw38.supply data38 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch01))))))
def jet39 : Step := raw39.supply data39 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet40 : Step := raw40.supply data40 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet41 : Step := raw41.supply data41 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet43 : Step := raw43.supply data43 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet44 : Step := raw44.supply data44 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet46 : Step := raw46.supply data46 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet47 : Step := raw47.supply data47 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet50 : Step := raw50.supply data50 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch01))))))
def jet51 : Step := raw51.supply data51 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet52 : Step := raw52.supply data52 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet53 : Step := raw53.supply data53 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet54 : Step := raw54.supply data54 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet55 : Step := raw55.supply data55 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet56 : Step := raw56.supply data56 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet57 : Step := raw57.supply data57 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet58 : Step := raw58.supply data58 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch01))))))
def jet61 : Step := raw61.supply data61 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet62 : Step := raw62.supply data62 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet63 : Step := raw63.supply data63 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet66 : Step := raw66.supply data66 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet67 : Step := raw67.supply data67 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet68 : Step := raw68.supply data68 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet69 : Step := raw69.supply data69 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet71 : Step := raw71.supply data71 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch01))))))
def jet72 : Step := raw72.supply data72 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet73 : Step := raw73.supply data73 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet77 : Step := raw77.supply data77 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet78 : Step := raw78.supply data78 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet79 : Step := raw79.supply data79 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet80 : Step := raw80.supply data80 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet81 : Step := raw81.supply data81 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch01))))))
def jet82 : Step := raw82.supply data82 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch01))))))

end
end Ericksen.AppendixJ.Contact
