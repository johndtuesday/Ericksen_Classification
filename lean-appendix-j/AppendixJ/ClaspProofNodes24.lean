import AppendixJ.ClaspProofNodes23

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw702 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet614) (.mul jet33 jet6)) (.add (.mul jet10 jet58) (.mul jet6 jet33))) (.add (.add (.mul (.x 4) jet623) (.mul jet82 jet28)) (.add (.mul jet4 jet130) (.mul jet28 jet82)))) (.add (.add (.mul (.x 5) jet565) (.mul jet81 jet1)) (.add (.mul jet44 jet128) (.mul jet1 jet81)))))
def raw703 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 2) jet591) (.mul jet51 jet4)) (.add (.mul jet22 jet82) (.mul jet4 jet51))) (.add (.add (.mul (.x 3) jet614) (.mul jet33 jet6)) (.add (.mul jet10 jet58) (.mul jet6 jet33))))) (.scale w24 (.add (.add (.add (.mul (.x 2) jet583) (.mul jet63 jet4)) (.add (.mul jet21 jet82) (.mul jet4 jet63))) (.add (.add (.mul (.x 7) jet614) (.mul jet33 jet3)) (.add (.mul jet10 jet69) (.mul jet3 jet33)))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) jet596) (.mul jet55 jet2)) (.add (.mul jet41 jet143) (.mul jet2 jet55))) (.add (.add (.mul (.x 3) jet564) (.mul jet54 jet6)) (.add (.mul jet23 jet58) (.mul jet6 jet54))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet570) (.mul jet80 jet19)) (.add (.mul jet40 jet129) (.mul jet19 jet80))) (.add (.add (.mul (.x 6) jet616) (.mul jet56 jet5)) (.add (.mul jet38 jet131) (.mul jet5 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) jet576) (.mul jet57 jet4)) (.add (.mul jet39 jet82) (.mul jet4 jet57))) (.add (.add (.mul (.x 5) jet565) (.mul jet81 jet1)) (.add (.mul jet44 jet128) (.mul jet1 jet81)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet563) (.mul jet67 jet6)) (.add (.mul jet14 jet58) (.mul jet6 jet67))) (.add (.add (.mul (.x 8) jet596) (.mul jet55 jet7)) (.add (.mul jet41 jet115) (.mul jet7 jet55)))))))) (.scale negOne raw702)))
def data703 : Step.Table :=
  [(0,[]),
   (1,[(64,coef5313)]),
   (2,[(2,coef5314),(128,coef5315),(4097,coef5316),(8192,coef5317),(262208,coef5318),
     (524288,coef5319),(16777217,coef5320),(16781312,coef5321),(33554432,coef5322),(1073741825,coef5323),
     (1073745920,coef5324),(1090519040,coef5325),(2147483648,coef5326),(68719476737,coef5327),(68719480832,coef5328),
     (68736253952,coef5329),(69793218560,coef5330),(137438953472,coef743)]),
   (3,[(66,coef5331),(192,coef5332),(4161,coef5333),(8256,coef5334),(262146,coef5335),
     (262272,coef5336),(266241,coef5337),(270336,coef5338),(524352,coef5339),(16777281,coef5340),
     (16781376,coef5341),(17039361,coef5342),(17043456,coef5343),(33554496,coef5344),(33816576,coef5345),
     (1073741889,coef5346),(1073745984,coef5347),(1074003969,coef5348),(1074008064,coef5349),(1090519104,coef5350),
     (1090781184,coef5351),(2147483712,coef5352),(2147745792,coef5353),(68719476801,coef5354),(68719480896,coef5355),
     (68719738881,coef5356),(68719742976,coef5357),(68736254016,coef5358),(68736516096,coef5359),(69793218624,coef5360),
     (69793480704,coef5361),(137438953536,coef5362)])]
def raw704 : Step := (.save (.add (.add (.add (.add (.mul (.x 6) jet583) (.mul jet63 jet5)) (.add (.mul jet21 jet131) (.mul jet5 jet63))) (.add (.add (.mul (.x 7) jet600) (.mul jet69 jet3)) (.add (.mul jet3 jet69) (.mul jet3 jet69)))) (.add (.add (.mul (.x 8) jet601) (.mul jet68 jet7)) (.add (.mul jet35 jet115) (.mul jet7 jet68)))))
def raw705 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.add (.mul (.x 1) jet578) (.mul jet128 jet19)) (.add (.mul jet1 jet129) (.mul jet19 jet128))) (.add (.add (.mul (.x 5) jet595) (.mul jet129 jet1)) (.add (.mul jet19 jet128) (.mul jet1 jet129))))) (.scale w40 (.add (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82))) (.add (.add (.mul (.x 2) jet623) (.mul jet82 jet4)) (.add (.mul jet4 jet82) (.mul jet4 jet82)))))) (.scale w41 (.add (.add (.add (.mul (.x 2) jet592) (.mul jet130 jet4)) (.add (.mul jet28 jet82) (.mul jet4 jet130))) (.add (.add (.mul (.x 4) jet623) (.mul jet82 jet28)) (.add (.mul jet4 jet130) (.mul jet28 jet82)))))) (.scale w42 (.add (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130))) (.add (.add (.mul (.x 4) jet592) (.mul jet130 jet28)) (.add (.mul jet28 jet130) (.mul jet28 jet130)))))) (.scale w30 (.add (.add (.add (.mul (.x 4) jet624) (.mul jet131 jet28)) (.add (.mul jet5 jet130) (.mul jet28 jet131))) (.add (.add (.mul (.x 6) jet592) (.mul jet130 jet5)) (.add (.mul jet28 jet131) (.mul jet5 jet130)))))) (.scale w43 (.add (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131))) (.add (.add (.mul (.x 6) jet624) (.mul jet131 jet5)) (.add (.mul jet5 jet131) (.mul jet5 jet131)))))) (.scale w2 (.add (.add (.add (.mul (.x 7) jet600) (.mul jet69 jet3)) (.add (.mul jet3 jet69) (.mul jet3 jet69))) (.add (.add (.mul (.x 7) jet600) (.mul jet69 jet3)) (.add (.mul jet3 jet69) (.mul jet3 jet69)))))) (.scale negOne (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet601) (.mul jet68 jet2)) (.add (.mul jet35 jet143) (.mul jet2 jet68))) (.add (.add (.mul (.x 7) jet564) (.mul jet54 jet3)) (.add (.mul jet23 jet69) (.mul jet3 jet54))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet570) (.mul jet80 jet19)) (.add (.mul jet40 jet129) (.mul jet19 jet80))) (.add (.add (.mul (.x 6) jet616) (.mul jet56 jet5)) (.add (.mul jet38 jet131) (.mul jet5 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 7) jet563) (.mul jet67 jet3)) (.add (.mul jet14 jet69) (.mul jet3 jet67))) (.add (.add (.mul (.x 8) jet601) (.mul jet68 jet7)) (.add (.mul jet35 jet115) (.mul jet7 jet68)))))))) (.scale negOne raw704)))
def raw706 : Step := (.save (.add (.scale w56 raw703) (.scale w1 raw705)))
def data706 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef1549),(128,coef5363),(4097,coef5364),(8192,coef5365),(262208,coef5366),
     (524288,coef5367),(16777217,coef5368),(16781312,coef5369),(33554432,coef5370),(1073741825,coef1549),
     (1073745920,coef5371),(1090519040,coef5372),(2147483648,coef5373)]),
   (3,[(66,coef5374),(192,coef5375),(4161,coef5376),(8256,coef5377),(262146,coef5378),
     (262272,coef5379),(266241,coef5380),(270336,coef5381),(524352,coef5382),(786432,coef5383),
     (16777281,coef5384),(16781376,coef5385),(17039361,coef5386),(17043456,coef5387),(33554496,coef5388),
     (33816576,coef5389),(1073741889,coef5390),(1073745984,coef5391),(1074003969,coef5392),(1074008064,coef5393),
     (1090519104,coef5394),(1090781184,coef5395),(2147483712,coef5396),(2147745792,coef5397),(68719476801,coef5398),
     (68719480896,coef5399),(68719738881,coef5400),(68719742976,coef5401),(68736254016,coef5402),(68736516096,coef5403),
     (69793218624,coef5404),(69793480704,coef2725),(137438953536,coef5405)])]
def raw707 : Step := (.wrap (.add (.add (.add (.add (.mul (.x 3) jet675) (.mul jet182 jet6)) (.add (.mul jet109 jet58) (.mul jet6 jet182))) (.add (.add (.mul (.x 4) jet685) (.mul jet198 jet28)) (.add (.mul jet66 jet130) (.mul jet28 jet198)))) (.add (.add (.mul (.x 5) raw706) (.mul jet134 jet1)) (.add (.mul jet120 jet128) (.mul jet1 jet134)))))
def data707 : Step.Table :=
  [(3,[(66,coef5406),(192,coef5407),(4161,coef5408),(8256,coef5409),(262146,coef5410),
     (262272,coef5411),(266241,coef5412),(270336,coef5413),(524352,coef5414),(16777281,coef5415),
     (16781376,coef5416),(17039361,coef5417),(17043456,coef5418),(33554496,coef5419),(33816576,coef5420),
     (1073741889,coef5421),(1073745984,coef5422),(1074003969,coef3833),(1074008064,coef5423),(1090519104,coef5424),
     (1090781184,coef5425),(2147483712,coef5426),(2147745792,coef1077),(68719476801,coef4846),(68719480896,coef5427),
     (68736254016,coef4845),(69793218624,coef4846)])]
def raw708 : Step := (.save (.scale w47 jet620))
def data708 : Step.Table :=
  [(0,[]),
   (1,[(64,coef5428)]),
   (2,[(2,coef848),(128,coef5429),(4097,coef5430),(8192,coef5431),(262208,coef5432),
     (524288,coef3686),(16777217,coef5433),(16781312,coef5434),(33554432,coef5435),(1073741825,coef5436),
     (1073745920,coef5437),(1090519040,coef5438),(2147483648,coef5439),(68719476737,coef4582),(68719480832,coef726),
     (68736253952,coef5440),(69793218560,w41),(137438953472,w71)]),
   (3,[(66,coef5441),(192,coef5442),(4161,coef5443),(8256,coef5444),(262146,coef5445),
     (262272,coef5446),(266241,coef5447),(270336,coef5448),(524352,coef5449),(786432,coef1136),
     (16777281,coef5450),(16781376,coef5451),(17039361,coef5452),(17043456,coef5453),(33554496,coef5454),
     (33816576,coef5455),(1073741889,coef5456),(1073745984,coef5457),(1074003969,coef5458),(1074008064,coef5459),
     (1090519104,coef5460),(1090781184,coef5461),(2147483712,coef5462),(2147745792,coef5463),(68719476801,coef5464),
     (68719480896,coef5465),(68719738881,coef5466),(68719742976,coef5467),(68736254016,coef5468),(68736516096,coef5469),
     (69793218624,coef5470),(69793480704,coef5471),(137438953536,coef5472),(137439215616,coef5473)])]
def raw709 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet569) (.mul jet53 jet2)) (.add (.mul jet29 jet143) (.mul jet2 jet53))) (.add (.add (.mul (.x 4) jet564) (.mul jet54 jet28)) (.add (.mul jet23 jet130) (.mul jet28 jet54))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet596) (.mul jet55 jet19)) (.add (.mul jet41 jet129) (.mul jet19 jet55))) (.add (.add (.mul (.x 3) jet616) (.mul jet56 jet6)) (.add (.mul jet38 jet58) (.mul jet6 jet56)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) jet563) (.mul jet67 jet28)) (.add (.mul jet14 jet130) (.mul jet28 jet67))) (.add (.add (.mul (.x 8) jet569) (.mul jet53 jet7)) (.add (.mul jet29 jet115) (.mul jet7 jet53)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet601) (.mul jet68 jet1)) (.add (.mul jet35 jet128) (.mul jet1 jet68))) (.add (.add (.mul (.x 7) jet576) (.mul jet57 jet3)) (.add (.mul jet39 jet69) (.mul jet3 jet57)))))) (.scale w47 raw708)))
def data709 : Step.Table :=
  [(0,[]),
   (1,[(64,coef5474)]),
   (2,[(2,coef1311),(128,coef5475),(4097,coef5476),(8192,coef5477),(262208,coef5478),
     (16777217,coef5479),(16781312,coef5480),(33554432,coef5481),(1073741825,coef5482),(1073745920,coef5483),
     (1090519040,coef5484),(2147483648,coef5485),(68719476737,coef318),(68719480832,coef5486)]),
   (3,[(66,coef5487),(192,coef5488),(4161,coef5489),(8256,coef5490),(262146,coef5491),
     (262272,coef5492),(266241,coef5493),(270336,coef5494),(524352,coef5495),(786432,coef723),
     (16777281,coef5496),(16781376,coef5497),(17039361,coef5498),(17043456,coef5499),(33554496,coef5500),
     (33816576,coef5501),(1073741889,coef5502),(1073745984,coef5503),(1074003969,coef5504),(1074008064,coef5505),
     (1090519104,coef5506),(1090781184,coef5507),(2147483712,coef5508),(2147745792,coef5509),(68719476801,coef5510),
     (68719480896,coef5511),(68719738881,coef4999),(68719742976,coef950),(68736254016,coef5512),(68736516096,coef5513),
     (69793218624,coef5514),(69793480704,coef5515),(137438953536,coef5516)])]
def raw710 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet53) (.mul jet29 jet2)) (.add (.mul (.x 4) jet54) (.mul jet23 jet28)))) (.scale w2 (.add (.add (.mul (.x 1) jet55) (.mul jet41 jet19)) (.add (.mul (.x 3) jet56) (.mul jet38 jet6))))) (.scale w1 (.add (.add (.mul (.x 4) jet67) (.mul jet14 jet28)) (.add (.mul (.x 8) jet53) (.mul jet29 jet7))))) (.scale w1 (.add (.add (.mul (.x 5) jet68) (.mul jet35 jet1)) (.add (.mul (.x 7) jet57) (.mul jet39 jet3))))) (.scale w47 jet200)))
def data710 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1480)]),
   (2,[(2,coef856),(128,coef1348),(4097,coef5517),(8192,coef5518),(262208,coef525),
     (524288,coef1124),(16777217,coef5519),(16781312,coef5520),(33554432,coef1485),(1073741825,coef5521),
     (1073745920,coef5522),(1090519040,coef5523),(2147483648,coef5524),(68719476737,coef1490),(68719480832,coef1491)]),
   (3,[(66,coef5525),(192,coef788),(4161,coef5526),(8256,coef5527),(262146,coef5528),
     (262272,coef5529),(266241,coef5530),(270336,coef5531),(524352,coef39),(786432,w45),
     (16777281,coef5532),(16781376,coef5533),(17039361,coef5534),(17043456,coef5535),(33554496,coef5536),
     (33816576,coef5537),(1073741889,coef5538),(1073745984,coef5539),(1074003969,coef5540),(1074008064,coef5541),
     (1090519104,coef5542),(1090781184,coef5543),(2147483712,coef5544),(2147745792,coef5545),(68719476801,coef5546),
     (68719480896,coef5547),(68719738881,coef1170),(68719742976,coef1490),(68736254016,coef5548),(68736516096,coef552),
     (69793218624,coef5549),(69793480704,coef554),(137438953536,coef2176)])]
def raw711 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet616) (.mul jet56 jet2)) (.add (.mul jet38 jet143) (.mul jet2 jet56))) (.add (.add (.mul (.x 1) jet564) (.mul jet54 jet19)) (.add (.mul jet23 jet129) (.mul jet19 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet576) (.mul jet57 jet2)) (.add (.mul jet39 jet143) (.mul jet2 jet57))) (.add (.add (.mul (.x 5) jet564) (.mul jet54 jet1)) (.add (.mul jet23 jet128) (.mul jet1 jet54)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet563) (.mul jet67 jet19)) (.add (.mul jet14 jet129) (.mul jet19 jet67))) (.add (.add (.mul (.x 8) jet616) (.mul jet56 jet7)) (.add (.mul jet38 jet115) (.mul jet7 jet56)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet570) (.mul jet80 jet6)) (.add (.mul jet40 jet58) (.mul jet6 jet80))) (.add (.add (.mul (.x 6) jet596) (.mul jet55 jet5)) (.add (.mul jet41 jet131) (.mul jet5 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67))) (.add (.add (.mul (.x 8) jet576) (.mul jet57 jet7)) (.add (.mul jet39 jet115) (.mul jet7 jet57)))))) (.add (.scale w1 (.wrap jet647)) (.scale w44 (.wrap jet612)))))
def data711 : Step.Table :=
  [(0,[]),
   (1,[(1,coef5116),(4096,coef5550),(16777216,coef1080),(1073741824,coef3699)]),
   (2,[(65,coef1041),(4160,coef5551),(262145,coef5552),(266240,coef5553),(16777280,coef5554),
     (17039360,coef5555),(1073741888,coef838),(1074003968,coef5556),(68719476800,coef5557)])]
def raw712 : Step := (.wrap (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 1) jet570) (.mul jet80 jet19)) (.add (.mul jet40 jet129) (.mul jet19 jet80))) (.add (.add (.mul (.x 6) jet616) (.mul jet56 jet5)) (.add (.mul jet38 jet131) (.mul jet5 jet56))))) (.scale w0 (.add (.add (.add (.mul (.x 5) jet570) (.mul jet80 jet1)) (.add (.mul jet40 jet128) (.mul jet1 jet80))) (.add (.add (.mul (.x 6) jet576) (.mul jet57 jet5)) (.add (.mul jet39 jet131) (.mul jet5 jet57)))))) (.zero)))
def data712 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1463)]),
   (2,[(128,coef2689),(4097,coef5558),(8192,coef5559),(262208,coef1299),(16777217,coef5558),
     (16781312,coef5560),(33554432,coef5561),(1073741825,coef4840),(1073745920,coef5562),(1090519040,coef5563),
     (2147483648,coef5564)]),
   (3,[(66,coef5565),(192,coef5566),(4161,coef5567),(8256,coef5568),(262272,coef5569),
     (266241,coef5570),(270336,coef5571),(524352,coef462),(16777281,coef5572),(16781376,coef5573),
     (17039361,coef5570),(17043456,coef5574),(33554496,coef5575),(33816576,coef5576),(1073741889,coef5577),
     (1073745984,coef5578),(1074003969,coef5579),(1074008064,coef2906),(1090519104,coef5580),(1090781184,coef5581),
     (2147483712,coef5582),(2147745792,coef5583),(68719476801,coef217),(68719480896,coef5584),(68719738881,coef185),
     (68719742976,coef5585),(68736254016,coef5586),(68736516096,coef5166),(69793218624,coef5587),(69793480704,coef5168),
     (137438953536,coef5588)])]
def raw713 : Step := (.wrap (.add (.add (.scale w0 (.add (.add (.mul (.x 1) jet80) (.mul jet40 jet19)) (.add (.mul (.x 6) jet56) (.mul jet38 jet5)))) (.scale w0 (.add (.add (.mul (.x 5) jet80) (.mul jet40 jet1)) (.add (.mul (.x 6) jet57) (.mul jet39 jet5))))) (.zero)))
def data713 : Step.Table :=
  [(0,[]),
   (1,[(64,coef249)]),
   (2,[(128,w45),(4097,coef164),(8192,coef2413),(262208,w0),(16777217,coef164),
     (16781312,coef323),(33554432,coef1540),(1073741825,w24),(1073745920,coef2907),(1090519040,coef1299),
     (2147483648,coef159)]),
   (3,[(66,coef892),(192,coef5589),(4161,coef5590),(8256,coef5591),(262272,coef1573),
     (266241,coef4189),(270336,coef3935),(16777281,coef5592),(16781376,coef5593),(17039361,coef4189),
     (17043456,coef5594),(33554496,coef5595),(33816576,coef5596),(1073741889,coef5597),(1073745984,coef5598),
     (1074003969,coef5599),(1074008064,coef2246),(1090519104,coef5600),(1090781184,coef5601),(2147483712,coef5602),
     (2147745792,coef1825),(68719480896,coef5603),(68719738881,coef811),(68736254016,coef5604),(68736516096,coef5605),
     (69793218624,coef5606),(69793480704,coef5607),(137438953536,coef5608)])]
def raw714 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 1) jet616) (.mul jet56 jet19)) (.add (.mul jet38 jet129) (.mul jet19 jet56))) (.add (.add (.mul (.x 1) jet616) (.mul jet56 jet19)) (.add (.mul jet38 jet129) (.mul jet19 jet56))))) (.scale w4 (.add (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81))) (.add (.add (.mul (.x 2) jet565) (.mul jet81 jet4)) (.add (.mul jet44 jet82) (.mul jet4 jet81)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet569) (.mul jet53 jet4)) (.add (.mul jet29 jet82) (.mul jet4 jet53))) (.add (.add (.mul (.x 4) jet565) (.mul jet81 jet28)) (.add (.mul jet44 jet130) (.mul jet28 jet81)))))) (.scale w6 (.add (.add (.add (.mul (.x 3) jet601) (.mul jet68 jet6)) (.add (.mul jet35 jet58) (.mul jet6 jet68))) (.add (.add (.mul (.x 7) jet596) (.mul jet55 jet3)) (.add (.mul jet41 jet69) (.mul jet3 jet55)))))) (.scale w7 (.add (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53))) (.add (.add (.mul (.x 4) jet569) (.mul jet53 jet28)) (.add (.mul jet29 jet130) (.mul jet28 jet53)))))) (.scale w8 (.add (.add (.add (.mul (.x 4) jet570) (.mul jet80 jet28)) (.add (.mul jet40 jet130) (.mul jet28 jet80))) (.add (.add (.mul (.x 6) jet569) (.mul jet53 jet5)) (.add (.mul jet29 jet131) (.mul jet5 jet53)))))) (.scale w9 (.add (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80))) (.add (.add (.mul (.x 6) jet570) (.mul jet80 jet5)) (.add (.mul jet40 jet131) (.mul jet5 jet80)))))) (.zero)))
def data714 : Step.Table :=
  [(0,[]),
   (1,[(1,coef3018),(4096,coef312),(16777216,coef1469),(1073741824,coef3018)]),
   (2,[(65,coef721),(4160,coef5609),(262145,coef1575),(266240,coef5610),(16777280,coef5611),
     (17039360,coef1299),(1073741888,coef5270),(1074003968,coef898),(68719476800,coef5612)])]
def raw715 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) jet56) (.mul jet38 jet19)) (.add (.mul (.x 1) jet56) (.mul jet38 jet19)))) (.scale w4 (.add (.add (.mul (.x 2) jet81) (.mul jet44 jet4)) (.add (.mul (.x 2) jet81) (.mul jet44 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet53) (.mul jet29 jet4)) (.add (.mul (.x 4) jet81) (.mul jet44 jet28))))) (.scale w6 (.add (.add (.mul (.x 3) jet68) (.mul jet35 jet6)) (.add (.mul (.x 7) jet55) (.mul jet41 jet3))))) (.scale w7 (.add (.add (.mul (.x 4) jet53) (.mul jet29 jet28)) (.add (.mul (.x 4) jet53) (.mul jet29 jet28))))) (.scale w8 (.add (.add (.mul (.x 4) jet80) (.mul jet40 jet28)) (.add (.mul (.x 6) jet53) (.mul jet29 jet5))))) (.scale w9 (.add (.add (.mul (.x 6) jet80) (.mul jet40 jet5)) (.add (.mul (.x 6) jet80) (.mul jet40 jet5))))) (.zero)))
def data715 : Step.Table :=
  [(0,[]),
   (1,[(1,w0),(4096,coef58),(16777216,coef58),(1073741824,w0)]),
   (2,[(65,coef396),(4160,coef836),(266240,w0),(16777280,coef322),(17039360,w0),
     (1073741888,coef396),(68719476800,coef113)])]
def raw716 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet576) (.mul jet57 jet2)) (.add (.mul jet39 jet143) (.mul jet2 jet57))) (.add (.add (.mul (.x 5) jet564) (.mul jet54 jet1)) (.add (.mul jet23 jet128) (.mul jet1 jet54))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet601) (.mul jet68 jet4)) (.add (.mul jet35 jet82) (.mul jet4 jet68))) (.add (.add (.mul (.x 7) jet565) (.mul jet81 jet3)) (.add (.mul jet44 jet69) (.mul jet3 jet81)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet570) (.mul jet80 jet6)) (.add (.mul jet40 jet58) (.mul jet6 jet80))) (.add (.add (.mul (.x 6) jet596) (.mul jet55 jet5)) (.add (.mul jet41 jet131) (.mul jet5 jet55)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet563) (.mul jet67 jet1)) (.add (.mul jet14 jet128) (.mul jet1 jet67))) (.add (.add (.mul (.x 8) jet576) (.mul jet57 jet7)) (.add (.mul jet39 jet115) (.mul jet7 jet57)))))) (.scale w44 (.wrap jet612))))
def data716 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef3016),(4160,coef5613),(262145,coef981),(266240,coef5171),(16777280,coef5614),
     (17039360,coef1463),(1073741888,coef5615),(1074003968,coef1725),(68719476800,coef729)])]

theorem batch24 :
    (((raw703.verify data703 &&
    (raw706.verify data706 &&
    raw707.verify data707)) &&
    (raw708.verify data708 &&
    (raw709.verify data709 &&
    raw710.verify data710))) &&
    ((raw711.verify data711 &&
    (raw712.verify data712 &&
    raw713.verify data713)) &&
    (raw714.verify data714 &&
    (raw715.verify data715 &&
    raw716.verify data716)))) = true := by
  decide +kernel

def jet703 : Step := raw703.supply data703 (Step.lhs (Step.lhs (Step.lhs batch24)))
def jet706 : Step := raw706.supply data706 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch24))))
def jet707 : Step := raw707.supply data707 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch24))))
def jet708 : Step := raw708.supply data708 (Step.lhs (Step.rhs (Step.lhs batch24)))
def jet709 : Step := raw709.supply data709 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch24))))
def jet710 : Step := raw710.supply data710 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch24))))
def jet711 : Step := raw711.supply data711 (Step.lhs (Step.lhs (Step.rhs batch24)))
def jet712 : Step := raw712.supply data712 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch24))))
def jet713 : Step := raw713.supply data713 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch24))))
def jet714 : Step := raw714.supply data714 (Step.lhs (Step.rhs (Step.rhs batch24)))
def jet715 : Step := raw715.supply data715 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch24))))
def jet716 : Step := raw716.supply data716 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch24))))

end
end Ericksen.AppendixJ.Contact
