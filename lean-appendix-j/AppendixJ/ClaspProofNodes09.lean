import AppendixJ.ClaspProofNodes08

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw423 : Step := (.save (.add (.add (.mul (.x 0) jet150) (.mul (.x 1) jet26)) (.mul (.x 2) jet205)))
def raw424 : Step := (.save (.add (.add (.add (.mul (.x 0) jet151) (.mul jet20 jet20)) (.add (.mul (.x 1) jet153) (.mul jet2 jet9))) (.add (.mul (.x 2) jet188) (.mul jet23 jet10))))
def raw425 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet151) (.mul jet20 jet20)) (.add (.mul (.x 0) jet151) (.mul jet20 jet20)))) (.scale w17 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w18 (.add (.add (.mul (.x 3) jet193) (.mul jet21 jet22)) (.add (.mul (.x 7) jet225) (.mul jet22 jet21))))) (.scale w19 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w20 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w21 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet155) (.mul jet19 jet20)) (.add (.mul (.x 1) jet153) (.mul jet2 jet9)))) (.scale w1 (.add (.add (.mul (.x 0) jet170) (.mul jet1 jet20)) (.add (.mul (.x 5) jet153) (.mul jet2 jet8))))) (.scale w2 (.add (.add (.mul (.x 1) jet112) (.mul jet7 jet9)) (.add (.mul (.x 8) jet155) (.mul jet19 jet13))))) (.scale w3 (.add (.add (.mul (.x 3) jet156) (.mul jet5 jet22)) (.add (.mul (.x 6) jet152) (.mul jet6 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet112) (.mul jet7 jet8)) (.add (.mul (.x 8) jet170) (.mul jet1 jet13))))))) (.scale negOne raw424)))
def raw426 : Step := (.save (.add (.add (.add (.mul (.x 0) jet111) (.mul jet13 jet20)) (.add (.mul (.x 1) jet112) (.mul jet7 jet9))) (.add (.mul (.x 2) jet110) (.mul jet14 jet10))))
def raw427 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet330) (.mul jet8 jet9)) (.add (.mul (.x 5) jet319) (.mul jet9 jet8)))) (.scale w28 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w29 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w30 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w31 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w32 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.scale w1 (.add (.add (.mul (.x 8) jet111) (.mul jet13 jet13)) (.add (.mul (.x 8) jet111) (.mul jet13 jet13))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet170) (.mul jet1 jet20)) (.add (.mul (.x 5) jet153) (.mul jet2 jet8)))) (.scale w1 (.add (.add (.mul (.x 2) jet184) (.mul jet3 jet10)) (.add (.mul (.x 7) jet179) (.mul jet4 jet21))))) (.scale w3 (.add (.add (.mul (.x 3) jet156) (.mul jet5 jet22)) (.add (.mul (.x 6) jet152) (.mul jet6 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet112) (.mul jet7 jet8)) (.add (.mul (.x 8) jet170) (.mul jet1 jet13))))))) (.scale negOne raw426)))
def data427 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1303)])]
def raw428 : Step := (.wrap (.add (.add (.add raw423 (.scale w47 (.wrap raw425))) (.wrap raw427)) (.scale w47 (.wrap jet172))))
def data428 : Step.Table :=
  [(3,[(66,coef3243),(192,coef3244),(4161,coef3245),(8256,coef3246),(262146,coef3247),
     (262272,coef2244),(266241,coef3248),(270336,coef3249),(524352,coef3250),(786432,coef1707),
     (16777281,coef3251),(16781376,coef3252),(17039361,coef3253),(17043456,coef3254),(33554496,coef3255),
     (33816576,coef3256),(1073741889,coef2003),(1073745984,coef3257),(1074003969,coef3258),(1074008064,coef3259),
     (1090519104,coef3260),(1090781184,coef3261),(2147483712,coef3262),(2147745792,coef3263),(68719476801,coef3264),
     (68719480896,coef3265),(68719738881,coef2389),(68719742976,coef3266),(68736254016,coef3267),(68736516096,coef3268),
     (69793218624,coef3269),(69793480704,coef670),(137438953536,coef2943)])]
def raw429 : Step := (.save (.scale w47 jet348))
def data429 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef53),(4160,coef3270),(262145,coef176),(266240,coef169),(16777280,coef3271),
     (1073741888,coef53),(68719476800,coef1688)])]
def raw430 : Step := (.save (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet52) (.mul jet11 jet2)) (.add (.mul (.x 4) jet27) (.mul jet20 jet28)))) (.scale w1 (.add (.add (.mul (.x 1) jet51) (.mul jet22 jet19)) (.add (.mul (.x 3) jet62) (.mul jet9 jet6))))) (.scale w0 (.add (.add (.mul (.x 3) jet61) (.mul jet8 jet6)) (.add (.mul (.x 5) jet51) (.mul jet22 jet1))))) (.add (.scale w1 jet177) (.scale w1 raw429))))
def data430 : Step.Table :=
  [(0,[]),
   (1,[(1,coef169),(4096,coef981),(16777216,coef3018),(1073741824,coef169)]),
   (2,[(65,coef3272),(4160,coef1574),(262145,coef205),(266240,coef3273),(16777280,coef3274),
     (17039360,coef2363),(1073741888,coef3275),(1074003968,coef3276),(68719476800,coef3277)])]
def raw431 : Step := (.save (.add (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet51) (.mul jet22 jet2)) (.add (.mul (.x 3) jet27) (.mul jet20 jet6)))) (.scale w10 (.add (.add (.mul (.x 1) jet34) (.mul jet12 jet19)) (.add (.mul (.x 6) jet62) (.mul jet9 jet5))))) (.scale w0 (.add (.add (.mul (.x 2) jet61) (.mul jet8 jet4)) (.add (.mul (.x 5) jet33) (.mul jet10 jet1))))) (.scale w10 (.add (.add (.mul (.x 3) jet18) (.mul jet13 jet6)) (.add (.mul (.x 8) jet51) (.mul jet22 jet7))))) (.scale w45 jet161)))
def data431 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3010),(16777216,coef3010)]),
   (2,[(4160,coef3011),(266240,coef552),(16777280,coef2012),(17039360,coef552),(1074003968,coef3278),
     (68719476800,coef321)])]
def raw432 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet18) (.mul jet13 jet2)) (.add (.mul (.x 8) jet27) (.mul jet20 jet7)))) (.scale w34 (.add (.add (.mul (.x 2) jet33) (.mul jet10 jet4)) (.add (.mul (.x 2) jet33) (.mul jet10 jet4))))) (.scale w35 (.add (.add (.mul (.x 2) jet34) (.mul jet12 jet4)) (.add (.mul (.x 6) jet33) (.mul jet10 jet5))))) (.scale w2 (.add (.add (.mul (.x 3) jet51) (.mul jet22 jet6)) (.add (.mul (.x 3) jet51) (.mul jet22 jet6))))) (.scale w36 (.add (.add (.mul (.x 4) jet52) (.mul jet11 jet28)) (.add (.mul (.x 4) jet52) (.mul jet11 jet28))))) (.scale w30 (.add (.add (.mul (.x 4) jet34) (.mul jet12 jet28)) (.add (.mul (.x 6) jet52) (.mul jet11 jet5))))) (.scale w37 (.add (.add (.mul (.x 6) jet34) (.mul jet12 jet5)) (.add (.mul (.x 6) jet34) (.mul jet12 jet5))))) (.zero)))
def data432 : Step.Table :=
  [(0,[]),
   (1,[(64,coef738)]),
   (2,[(2,coef670),(128,coef3279),(4097,coef3280),(8192,coef3281),(262208,coef3282),
     (524288,coef649),(16777217,coef3283),(16781312,coef3284),(33554432,coef3285),(1073741825,coef3286),
     (1073745920,coef3287),(1090519040,coef3288),(2147483648,coef3289),(68719476737,coef282),(68719480832,coef1838)]),
   (3,[(66,coef3290),(192,coef3291),(4161,coef3292),(8256,coef3293),(262146,coef398),
     (262272,coef3294),(266241,coef3295),(270336,coef3296),(524352,coef3297),(786432,coef321),
     (16777281,coef3298),(16781376,coef3299),(17039361,coef3300),(17043456,coef3301),(33554496,coef3302),
     (33816576,coef3303),(1073741889,coef3304),(1073745984,coef3305),(1074003969,coef3306),(1074008064,coef3307),
     (1090519104,coef3308),(1090781184,coef3309),(2147483712,coef3310),(2147745792,coef3311),(68719476801,coef3312),
     (68719480896,coef3313),(68719738881,coef322),(68719742976,coef1124),(68736254016,coef3314),(68736516096,coef723),
     (69793218624,coef3315),(69793480704,coef536),(137438953536,coef3316)])]
def raw433 : Step := (.save (.add (.zero) (.scale w1 raw429)))
def data433 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef53),(4160,coef3270),(262145,coef176),(266240,coef169),(16777280,coef3271),
     (1073741888,coef53),(68719476800,coef1688)])]
def raw434 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet51) (.mul jet22 jet4)) (.add (.mul (.x 3) jet33) (.mul jet10 jet6)))) (.scale w24 (.add (.add (.mul (.x 2) jet63) (.mul jet21 jet4)) (.add (.mul (.x 7) jet33) (.mul jet10 jet3))))) (.zero)))
def data434 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(4097,coef827),(8192,coef3010),(16777217,coef827),(33554432,coef1442),(1073745920,coef827),
     (1090519040,coef827)])]
def raw435 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw431) (.mul jet226 jet6)) (.add (.mul jet10 jet51) (.mul jet22 jet33))) (.add (.add (.mul (.x 4) jet178) (.mul jet179 jet28)) (.add (.mul jet4 jet52) (.mul jet11 jet82)))) (.add (.add (.mul (.x 5) raw434) (.mul jet103 jet1)) (.add (.mul jet44 jet61) (.mul jet8 jet81)))))
def raw436 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 2) raw430) (.mul jet225 jet4)) (.add (.mul jet22 jet33) (.mul jet10 jet51))) (.add (.add (.mul (.x 3) raw431) (.mul jet226 jet6)) (.add (.mul jet10 jet51) (.mul jet22 jet33))))) (.scale w24 (.add (.add (.add (.mul (.x 2) jet192) (.mul jet193 jet4)) (.add (.mul jet21 jet33) (.mul jet10 jet63))) (.add (.add (.mul (.x 7) raw431) (.mul jet226 jet3)) (.add (.mul jet10 jet63) (.mul jet21 jet33)))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.add (.mul (.x 0) raw432) (.mul jet227 jet2)) (.add (.mul jet41 jet27) (.mul jet20 jet55))) (.add (.add (.mul (.x 3) jet187) (.mul jet188 jet6)) (.add (.mul jet23 jet51) (.mul jet22 jet54))))) (.scale w10 (.add (.add (.add (.mul (.x 1) jet189) (.mul jet108 jet19)) (.add (.mul jet40 jet62) (.mul jet9 jet80))) (.add (.add (.mul (.x 6) jet190) (.mul jet102 jet5)) (.add (.mul jet38 jet34) (.mul jet12 jet56)))))) (.scale w0 (.add (.add (.add (.mul (.x 2) raw433) (.mul jet98 jet4)) (.add (.mul jet39 jet33) (.mul jet10 jet57))) (.add (.add (.mul (.x 5) raw434) (.mul jet103 jet1)) (.add (.mul jet44 jet61) (.mul jet8 jet81)))))) (.scale w10 (.add (.add (.add (.mul (.x 3) jet191) (.mul jet110 jet6)) (.add (.mul jet14 jet51) (.mul jet22 jet67))) (.add (.add (.mul (.x 8) raw432) (.mul jet227 jet7)) (.add (.mul jet41 jet18) (.mul jet13 jet55)))))))) (.scale negOne raw435)))
def raw437 : Step := (.save (.add (.add (.add (.scale w59 (.wrap jet195)) (.scale w61 (.wrap raw436))) (.scale w58 jet199)) (.scale w59 (.wrap jet142))))
def raw438 : Step := (.save (.add (.add (.scale w58 (.wrap jet316)) (.scale w59 (.wrap jet297))) (.scale w58 jet306)))
def raw439 : Step := (.save (.add (.add (.mul (.x 6) jet350) (.mul (.x 7) jet122)) (.mul (.x 8) jet230)))
def raw440 : Step := (.wrap (.add (.add (.wrap raw437) (.scale negOne (.wrap raw438))) (.scale negOne raw439)))
def data440 : Step.Table :=
  [(3,[(66,coef3317),(192,coef3318),(4161,coef3319),(8256,coef3320),(262146,coef187),
     (262272,coef3321),(266241,coef3322),(270336,coef3323),(524352,coef3324),(16777281,coef3325),
     (16781376,coef3326),(17039361,coef3327),(17043456,coef3328),(33554496,coef3329),(33816576,coef3330),
     (1073741889,coef3331),(1073745984,coef3332),(1074003969,coef3333),(1074008064,coef3334),(1090519104,coef3335),
     (1090781184,coef3336),(2147483712,coef3337),(2147745792,coef3338),(68719476801,coef3339),(68719480896,coef3340),
     (68719738881,coef3341),(68719742976,coef3342),(68736254016,coef3343),(68736516096,coef3344),(69793218624,coef3345),
     (69793480704,coef3346),(137438953536,coef3347)])]
def raw441 : Step := (.save (.add (.scale w1 raw425) (.scale w47 raw427)))
def data441 : Step.Table :=
  [(0,[(0,coef1081)]),
   (1,[(262144,coef3348)]),
   (3,[(66,coef3349),(192,coef3350),(4161,coef3351),(8256,coef3352),(262146,coef3353),
     (262272,coef3354),(266241,coef3355),(270336,coef3356),(524352,coef3357),(786432,coef1825),
     (16777281,coef3358),(16781376,coef3359),(17039361,coef3360),(17043456,coef3361),(33554496,coef3362),
     (33816576,coef3363),(1073741889,coef3364),(1073745984,coef3365),(1074003969,coef3366),(1074008064,coef3367),
     (1090519104,coef3368),(1090781184,coef3369),(2147483712,coef3370),(2147745792,coef3371),(68719476801,coef3372),
     (68719480896,coef3373),(68719738881,coef444),(68719742976,coef3374),(68736254016,coef3375),(68736516096,coef3376),
     (69793218624,coef3377),(69793480704,coef897),(137438953536,coef3378)])]
def raw442 : Step := (.wrap (.add (.add (.add (.mul (.x 0) jet337) (.mul jet150 jet20)) (.add (.mul (.x 1) raw441) (.mul jet26 jet9))) (.add (.mul (.x 2) (.wrap jet327)) (.mul jet205 jet10))))
def data442 : Step.Table :=
  [(3,[(66,coef3379),(192,coef3380),(4161,coef3381),(8256,coef3382),(262146,coef3383),
     (262272,coef3384),(266241,coef3385),(270336,coef3386),(524352,coef3387),(786432,coef3388),
     (16777281,coef3389),(16781376,coef3390),(17039361,coef3391),(17043456,coef3392),(33554496,coef3393),
     (33816576,coef3394),(1073741889,coef3395),(1073745984,coef3396),(1074003969,coef3397),(1074008064,coef3398),
     (1090519104,coef3399),(1090781184,coef3400),(2147483712,coef3401),(2147745792,coef3402),(68719476801,coef3403),
     (68719480896,coef3404),(68719738881,coef3405),(68719742976,coef3406),(68736254016,coef3407),(68736516096,coef2292),
     (69793218624,coef3408),(69793480704,coef3409),(137438953536,coef3410)])]
def raw443 : Step := (.wrap (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet319) (.mul jet9 jet20)) (.add (.mul (.x 1) jet151) (.mul jet20 jet9)))) (.scale w1 (.add (.add (.mul (.x 0) jet330) (.mul jet8 jet20)) (.add (.mul (.x 5) jet151) (.mul jet20 jet8))))) (.scale w2 (.add (.add (.mul (.x 1) jet111) (.mul jet13 jet9)) (.add (.mul (.x 8) jet319) (.mul jet9 jet13))))) (.scale w3 (.add (.add (.mul (.x 3) jet318) (.mul jet12 jet22)) (.add (.mul (.x 6) jet225) (.mul jet22 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet111) (.mul jet13 jet8)) (.add (.mul (.x 8) jet330) (.mul jet8 jet13))))) (.add (.scale w1 jet337) (.scale w44 jet333))))
def data443 : Step.Table :=
  [(0,[(0,coef519)]),
   (1,[(262144,coef3029)]),
   (2,[(2,coef3411),(128,coef3412),(4097,coef3413),(8192,coef3414),(262208,coef2839),
     (524288,coef3405),(16777217,coef3415),(16781312,coef3416),(33554432,coef3417),(1073741825,coef3418),
     (1073745920,coef3419),(1090519040,coef3420),(2147483648,coef3421),(68719476737,coef3422),(68719480832,coef2835),
     (68736253952,coef1237),(69793218560,coef3422),(137438953472,coef3423)]),
   (3,[(66,coef3424),(192,coef3425),(4161,coef3426),(8256,coef3427),(262146,coef2814),
     (262272,coef3428),(266241,coef3429),(270336,coef3430),(524352,coef3431),(786432,coef326),
     (16777281,coef3432),(16781376,coef3433),(17039361,coef3434),(17043456,coef3435),(33554496,coef3436),
     (33816576,coef3437),(1073741889,coef3438),(1073745984,coef3439),(1074003969,coef3440),(1074008064,coef3441),
     (1090519104,coef3442),(1090781184,coef3443),(2147483712,coef3444),(2147745792,coef3445),(68719476801,coef3446),
     (68719480896,coef3447),(68719738881,coef3448),(68719742976,coef3449),(68736254016,coef3450),(68736516096,coef205),
     (69793218624,coef3451),(69793480704,w43),(137438953536,coef3452),(137439215616,coef487)])]
def raw444 : Step := (.wrap (.add (.add (.scale w0 (.add (.add (.mul (.x 1) jet318) (.mul jet12 jet9)) (.add (.mul (.x 6) jet319) (.mul jet9 jet12)))) (.scale w0 (.add (.add (.mul (.x 5) jet318) (.mul jet12 jet8)) (.add (.mul (.x 6) jet330) (.mul jet8 jet12))))) (.zero)))
def data444 : Step.Table :=
  [(0,[]),
   (1,[(1073741824,coef1237)]),
   (2,[(1073741888,coef3453)])]
def raw445 : Step := (.wrap (.add (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) jet225) (.mul jet22 jet20)) (.add (.mul (.x 3) jet151) (.mul jet20 jet22)))) (.scale w0 (.add (.add (.mul (.x 1) jet147) (.mul jet11 jet9)) (.add (.mul (.x 4) jet319) (.mul jet9 jet11))))) (.scale w11 (.add (.add (.mul (.x 1) jet318) (.mul jet12 jet9)) (.add (.mul (.x 6) jet319) (.mul jet9 jet12))))) (.scale w11 (.add (.add (.mul (.x 3) jet111) (.mul jet13 jet22)) (.add (.mul (.x 8) jet225) (.mul jet22 jet13))))) (.scale w46 jet351)))
def data445 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3454),(16777216,coef3454)]),
   (2,[(4160,coef3455),(266240,coef3456),(16777280,coef434),(17039360,coef3456),(1074003968,coef3457),
     (68719476800,coef3458)])]
def raw446 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet151) (.mul jet20 jet20)) (.add (.mul (.x 0) jet151) (.mul jet20 jet20)))) (.scale w17 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w18 (.add (.add (.mul (.x 3) jet193) (.mul jet21 jet22)) (.add (.mul (.x 7) jet225) (.mul jet22 jet21))))) (.scale w19 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w20 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w21 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.zero)))
def data446 : Step.Table :=
  [(0,[(0,coef312)]),
   (1,[(262144,coef3018)]),
   (2,[(2,coef3459),(128,coef3460),(4097,coef3461),(8192,coef3462),(262208,coef721),
     (524288,coef177),(16777217,coef3463),(16781312,coef3464),(33554432,coef3465),(1073741825,coef3466),
     (1073745920,coef3467),(1090519040,coef3468),(2147483648,coef3469),(68719476737,coef159),(68719480832,coef1169),
     (68736253952,coef3470),(69793218560,coef2835),(137438953472,coef3471)]),
   (3,[(66,coef1538),(192,coef3472),(4161,coef3473),(8256,coef3474),(262146,coef3475),
     (262272,coef3476),(266241,coef3477),(270336,coef3478),(524352,coef68),(786432,coef515),
     (16777281,coef3479),(16781376,coef3480),(17039361,coef3481),(17043456,coef3482),(33554496,coef3483),
     (33816576,coef3484),(1073741889,coef3485),(1073745984,coef3486),(1074003969,coef3487),(1074008064,coef3488),
     (1090519104,coef3489),(1090781184,coef3490),(2147483712,coef3491),(2147745792,coef3492),(68719476801,coef3493),
     (68719480896,coef3494),(68719738881,coef1293),(68719742976,coef3374),(68736254016,coef3495),(68736516096,coef3496),
     (69793218624,coef3497),(69793480704,coef3498),(137438953536,coef3499)])]
def raw447 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet330) (.mul jet8 jet9)) (.add (.mul (.x 5) jet319) (.mul jet9 jet8)))) (.scale w28 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w29 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w30 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w31 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w32 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.scale w1 (.add (.add (.mul (.x 8) jet111) (.mul jet13 jet13)) (.add (.mul (.x 8) jet111) (.mul jet13 jet13))))) (.zero)))
def data447 : Step.Table :=
  [(0,[]),
   (1,[(64,coef282)]),
   (2,[(2,coef189),(128,coef3500),(4097,coef3501),(8192,coef3502),(262208,coef1236),
     (524288,coef159),(16777217,coef3503),(16781312,coef3504),(33554432,coef3505),(1073741825,coef3506),
     (1073745920,coef3507),(1090519040,coef3508),(2147483648,coef3509),(68719476737,coef1340),(68719480832,coef249),
     (68736253952,coef51),(69793218560,coef54)]),
   (3,[(66,coef3510),(192,coef3511),(4161,coef3512),(8256,coef3513),(262146,coef2),
     (262272,coef3514),(266241,coef4),(270336,coef5),(524352,coef3515),(786432,coef7),
     (16777281,coef3516),(16781376,coef3517),(17039361,coef8),(17043456,coef9),(33554496,coef3518),
     (33816576,coef10),(1073741889,coef3519),(1073745984,coef3520),(1074003969,coef3521),(1074008064,coef3522),
     (1090519104,coef3523),(1090781184,coef3524),(2147483712,coef3525),(2147745792,coef3526),(68719476801,coef273),
     (68719480896,coef2586),(68719738881,coef112),(68719742976,coef3527),(68736254016,w44),(68736516096,coef380),
     (69793218624,coef3528),(69793480704,coef3529),(137438953536,coef3530)])]
def raw448 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet193) (.mul jet21 jet20)) (.add (.mul (.x 7) jet151) (.mul jet20 jet21)))) (.scale w1 (.add (.add (.mul (.x 1) jet318) (.mul jet12 jet9)) (.add (.mul (.x 6) jet319) (.mul jet9 jet12))))) (.scale w1 (.add (.add (.mul (.x 3) jet111) (.mul jet13 jet22)) (.add (.mul (.x 8) jet225) (.mul jet22 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) jet318) (.mul jet12 jet8)) (.add (.mul (.x 6) jet330) (.mul jet8 jet12))))) (.scale w1 jet351)))
def data448 : Step.Table :=
  [(0,[]),
   (1,[(1,coef169),(4096,coef3531),(16777216,coef58),(1073741824,coef169)]),
   (2,[(65,coef3532),(4160,coef3533),(262145,coef176),(266240,coef3534),(16777280,coef3535),
     (17039360,coef3536),(1073741888,coef3537),(1074003968,coef2837),(68719476800,coef3538)])]

theorem batch09 :
    ((((raw427.verify data427 &&
    raw428.verify data428) &&
    (raw429.verify data429 &&
    raw430.verify data430)) &&
    ((raw431.verify data431 &&
    raw432.verify data432) &&
    (raw433.verify data433 &&
    raw434.verify data434))) &&
    (((raw440.verify data440 &&
    raw441.verify data441) &&
    (raw442.verify data442 &&
    raw443.verify data443)) &&
    ((raw444.verify data444 &&
    raw445.verify data445) &&
    (raw446.verify data446 &&
    (raw447.verify data447 &&
    raw448.verify data448))))) = true := by
  decide +kernel

def jet427 : Step := raw427.supply data427 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch09))))
def jet428 : Step := raw428.supply data428 (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch09))))
def jet429 : Step := raw429.supply data429 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch09))))
def jet430 : Step := raw430.supply data430 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch09))))
def jet431 : Step := raw431.supply data431 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch09))))
def jet432 : Step := raw432.supply data432 (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch09))))
def jet433 : Step := raw433.supply data433 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch09))))
def jet434 : Step := raw434.supply data434 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch09))))
def jet440 : Step := raw440.supply data440 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch09))))
def jet441 : Step := raw441.supply data441 (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch09))))
def jet442 : Step := raw442.supply data442 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch09))))
def jet443 : Step := raw443.supply data443 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch09))))
def jet444 : Step := raw444.supply data444 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch09))))
def jet445 : Step := raw445.supply data445 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch09))))
def jet446 : Step := raw446.supply data446 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch09))))
def jet447 : Step := raw447.supply data447 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch09)))))
def jet448 : Step := raw448.supply data448 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch09)))))

end
end Ericksen.AppendixJ.Contact
