import AppendixJ.ClaspProofNodes10

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw454 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet453) (.mul jet111 jet20)) (.add (.mul jet13 jet151) (.mul jet20 jet111))) (.add (.add (.mul (.x 1) jet447) (.mul jet112 jet9)) (.add (.mul jet7 jet319) (.mul jet9 jet112)))) (.add (.add (.mul (.x 2) jet358) (.mul jet110 jet10)) (.add (.mul jet14 jet226) (.mul jet10 jet110)))))
def raw455 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet451) (.mul jet330 jet9)) (.add (.mul jet8 jet319) (.mul jet9 jet330))) (.add (.add (.mul (.x 5) jet452) (.mul jet319 jet8)) (.add (.mul jet9 jet330) (.mul jet8 jet319))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226))) (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet445) (.mul jet147 jet10)) (.add (.mul jet11 jet226) (.mul jet10 jet147))) (.add (.add (.mul (.x 4) jet366) (.mul jet226 jet11)) (.add (.mul jet10 jet147) (.mul jet11 jet226)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet444) (.mul jet318 jet10)) (.add (.mul jet12 jet226) (.mul jet10 jet318))) (.add (.add (.mul (.x 6) jet366) (.mul jet226 jet12)) (.add (.mul jet10 jet318) (.mul jet12 jet226)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147))) (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318))) (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet453) (.mul jet111 jet13)) (.add (.mul jet13 jet111) (.mul jet13 jet111))) (.add (.add (.mul (.x 8) jet453) (.mul jet111 jet13)) (.add (.mul jet13 jet111) (.mul jet13 jet111)))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet334) (.mul jet170 jet20)) (.add (.mul jet1 jet151) (.mul jet20 jet170))) (.add (.add (.mul (.x 5) jet446) (.mul jet153 jet8)) (.add (.mul jet2 jet330) (.mul jet8 jet153))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet353) (.mul jet184 jet10)) (.add (.mul jet3 jet226) (.mul jet10 jet184))) (.add (.add (.mul (.x 7) jet342) (.mul jet179 jet21)) (.add (.mul jet4 jet193) (.mul jet21 jet179)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet344) (.mul jet156 jet22)) (.add (.mul jet5 jet225) (.mul jet22 jet156))) (.add (.add (.mul (.x 6) jet448) (.mul jet152 jet12)) (.add (.mul jet6 jet318) (.mul jet12 jet152)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet447) (.mul jet112 jet8)) (.add (.mul jet7 jet330) (.mul jet8 jet112))) (.add (.add (.mul (.x 8) jet334) (.mul jet170 jet13)) (.add (.mul jet1 jet111) (.mul jet13 jet170)))))))) (.scale negOne raw454)))
def raw456 : Step := (.save (.add (.zero) (.scale w1 jet441)))
def data456 : Step.Table :=
  [(0,[(0,coef1081)]),
   (1,[(262144,coef3348)]),
   (3,[(66,coef3349),(192,coef3350),(4161,coef3351),(8256,coef3352),(262146,coef3353),
     (262272,coef3354),(266241,coef3355),(270336,coef3356),(524352,coef3357),(786432,coef1825),
     (16777281,coef3358),(16781376,coef3359),(17039361,coef3360),(17043456,coef3361),(33554496,coef3362),
     (33816576,coef3363),(1073741889,coef3364),(1073745984,coef3365),(1074003969,coef3366),(1074008064,coef3367),
     (1090519104,coef3368),(1090781184,coef3369),(2147483712,coef3370),(2147745792,coef3371),(68719476801,coef3372),
     (68719480896,coef3373),(68719738881,coef444),(68719742976,coef3374),(68736254016,coef3375),(68736516096,coef3376),
     (69793218624,coef3377),(69793480704,coef897),(137438953536,coef3378)])]
def raw457 : Step := (.save (.add (.add (.add (.scale w47 jet321) (.scale w47 jet323)) (.scale w1 jet325)) (.scale w1 jet327)))
def data457 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1193),(4096,coef390),(16777216,coef51),(1073741824,coef1193)]),
   (2,[(4160,coef3683),(262145,coef515),(266240,coef380),(16777280,coef3684),(17039360,coef3029),
     (1073741888,coef68),(1074003968,coef512),(68719476800,coef3685)])]
def raw458 : Step := (.save (.add (.add (.add (.add (.scale w22 (.add (.add (.mul (.x 0) jet154) (.mul jet28 jet20)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11)))) (.scale w22 (.add (.add (.mul (.x 1) jet184) (.mul jet3 jet9)) (.add (.mul (.x 7) jet155) (.mul jet19 jet21))))) (.scale w0 (.add (.add (.mul (.x 2) jet112) (.mul jet7 jet10)) (.add (.mul (.x 8) jet179) (.mul jet4 jet13))))) (.scale w23 (.add (.add (.mul (.x 5) jet184) (.mul jet3 jet8)) (.add (.mul (.x 7) jet170) (.mul jet1 jet21))))) (.scale w48 raw457)))
def data458 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef1456),(16777216,coef1456)]),
   (2,[(4160,coef1457),(266240,coef3686),(16777280,coef1459),(17039360,coef3686),(1074003968,coef723),
     (68719476800,coef1041)])]
def raw459 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 0) jet154) (.mul jet28 jet20)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11)))) (.scale w0 (.add (.add (.mul (.x 4) jet112) (.mul jet7 jet11)) (.add (.mul (.x 8) jet154) (.mul jet28 jet13))))) (.zero)))
def data459 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef946),(16777216,coef946)]),
   (2,[(4160,coef1470),(16777280,coef347),(1074003968,coef306)])]
def raw460 : Step := (.save (.scale w54 jet158))
def data460 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1169),(4096,coef1277),(16777216,coef1278),(1073741824,coef390)]),
   (2,[(65,w33),(4160,coef3687),(262145,w47),(266240,coef1282),(16777280,coef3688),
     (17039360,coef3689),(1073741888,coef1),(1074003968,coef1286),(68719476800,coef3690)])]
def raw461 : Step := (.save (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet184) (.mul jet3 jet20)) (.add (.mul (.x 7) jet153) (.mul jet2 jet21)))) (.scale w2 (.add (.add (.mul (.x 1) jet156) (.mul jet5 jet9)) (.add (.mul (.x 6) jet155) (.mul jet19 jet12))))) (.scale w0 (.add (.add (.mul (.x 7) jet112) (.mul jet7 jet21)) (.add (.mul (.x 8) jet184) (.mul jet3 jet13))))) (.add (.scale w47 raw460) (.scale w1 jet372))))
def data461 : Step.Table :=
  [(0,[]),
   (1,[(1,coef946),(4096,coef3691),(16777216,coef3692),(1073741824,coef946)]),
   (2,[(65,coef1470),(4160,coef3693),(262145,coef277),(266240,coef3694),(16777280,coef3695),
     (17039360,coef3696),(1073741888,w35),(1074003968,coef898),(68719476800,coef3697)])]
def raw462 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet184) (.mul jet3 jet20)) (.add (.mul (.x 7) jet153) (.mul jet2 jet21)))) (.scale w1 (.add (.add (.mul (.x 1) jet156) (.mul jet5 jet9)) (.add (.mul (.x 6) jet155) (.mul jet19 jet12))))) (.scale w1 (.add (.add (.mul (.x 3) jet112) (.mul jet7 jet22)) (.add (.mul (.x 8) jet152) (.mul jet6 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) jet156) (.mul jet5 jet8)) (.add (.mul (.x 6) jet170) (.mul jet1 jet12))))) (.scale w1 raw460)))
def data462 : Step.Table :=
  [(0,[]),
   (1,[(1,coef163),(4096,coef3698),(16777216,coef3699),(1073741824,coef163)]),
   (2,[(65,coef836),(4160,coef3700),(262145,coef1193),(266240,coef1273),(16777280,coef3701),
     (17039360,coef3702),(1073741888,coef1907),(1074003968,coef2292),(68719476800,coef3703)])]
def raw463 : Step := (.save (.add (.add (.add (.add (.scale w25 (.add (.add (.mul (.x 0) jet154) (.mul jet28 jet20)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11)))) (.scale w24 (.add (.add (.mul (.x 0) jet156) (.mul jet5 jet20)) (.add (.mul (.x 6) jet153) (.mul jet2 jet12))))) (.scale w25 (.add (.add (.mul (.x 1) jet184) (.mul jet3 jet9)) (.add (.mul (.x 7) jet155) (.mul jet19 jet21))))) (.scale w26 (.add (.add (.mul (.x 5) jet184) (.mul jet3 jet8)) (.add (.mul (.x 7) jet170) (.mul jet1 jet21))))) (.scale w49 raw457)))
def data463 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3704),(16777216,coef3704),(1073741824,coef1463)]),
   (2,[(4160,coef1464),(266240,coef3692),(16777280,coef433),(17039360,coef3692),(1073741888,coef1303),
     (68719476800,coef1169)])]
def raw464 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) jet155) (.mul jet19 jet9)) (.add (.mul (.x 1) jet155) (.mul jet19 jet9)))) (.scale w4 (.add (.add (.mul (.x 2) jet179) (.mul jet4 jet10)) (.add (.mul (.x 2) jet179) (.mul jet4 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet154) (.mul jet28 jet10)) (.add (.mul (.x 4) jet179) (.mul jet4 jet11))))) (.scale w6 (.add (.add (.mul (.x 3) jet184) (.mul jet3 jet22)) (.add (.mul (.x 7) jet152) (.mul jet6 jet21))))) (.scale w7 (.add (.add (.mul (.x 4) jet154) (.mul jet28 jet11)) (.add (.mul (.x 4) jet154) (.mul jet28 jet11))))) (.scale w8 (.add (.add (.mul (.x 4) jet156) (.mul jet5 jet11)) (.add (.mul (.x 6) jet154) (.mul jet28 jet12))))) (.scale w9 (.add (.add (.mul (.x 6) jet156) (.mul jet5 jet12)) (.add (.mul (.x 6) jet156) (.mul jet5 jet12))))) (.zero)))
def data464 : Step.Table :=
  [(0,[(0,coef249)]),
   (1,[(262144,coef1177)]),
   (2,[(2,coef2973),(4097,coef3705),(8192,coef3706),(16777217,coef44),(16781312,coef3707),
     (33554432,coef615),(1073741825,coef2406),(1073745920,coef3708),(1090519040,coef3709),(2147483648,coef2406),
     (68719480832,coef2980),(68736253952,coef2972)]),
   (3,[(66,coef2981),(4161,coef3710),(8256,coef3711),(262146,coef3712),(266241,coef2985),
     (270336,coef3713),(16777281,coef3714),(16781376,coef3715),(17039361,coef3716),(17043456,coef3717),
     (33554496,coef3718),(33816576,coef3719),(1073741889,coef3720),(1073745984,coef3721),(1074003969,coef3722),
     (1074008064,coef3723),(1090519104,coef3724),(1090781184,coef3725),(2147483712,coef3726),(2147745792,coef3727),
     (68719476801,coef3728),(68719480896,coef3729),(68736254016,coef3730),(69793218624,coef3000),(69793480704,coef398),
     (137438953536,coef3731),(137439215616,coef2808)])]
def raw465 : Step := (.save (.add (.zero) (.scale w1 raw457)))
def data465 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1193),(4096,coef390),(16777216,coef51),(1073741824,coef1193)]),
   (2,[(4160,coef3683),(262145,coef515),(266240,coef380),(16777280,coef3684),(17039360,coef3029),
     (1073741888,coef68),(1074003968,coef512),(68719476800,coef3685)])]
def raw466 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) raw464) (.mul jet62 jet20)) (.add (.mul jet9 jet153) (.mul jet2 jet319))) (.add (.add (.mul (.x 1) raw456) (.mul jet129 jet9)) (.add (.mul jet19 jet155) (.mul jet19 jet155)))) (.add (.add (.mul (.x 2) raw465) (.mul jet56 jet10)) (.add (.mul jet38 jet179) (.mul jet4 jet102)))))
def raw467 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 1) raw456) (.mul jet129 jet9)) (.add (.mul jet19 jet155) (.mul jet19 jet155))) (.add (.add (.mul (.x 1) raw456) (.mul jet129 jet9)) (.add (.mul jet19 jet155) (.mul jet19 jet155))))) (.scale w4 (.add (.add (.add (.mul (.x 2) raw458) (.mul jet82 jet10)) (.add (.mul jet4 jet179) (.mul jet4 jet179))) (.add (.add (.mul (.x 2) raw458) (.mul jet82 jet10)) (.add (.mul jet4 jet179) (.mul jet4 jet179)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) raw459) (.mul jet130 jet10)) (.add (.mul jet28 jet179) (.mul jet4 jet154))) (.add (.add (.mul (.x 4) raw458) (.mul jet82 jet11)) (.add (.mul jet4 jet154) (.mul jet28 jet179)))))) (.scale w6 (.add (.add (.add (.mul (.x 3) raw461) (.mul jet69 jet22)) (.add (.mul jet3 jet152) (.mul jet6 jet184))) (.add (.add (.mul (.x 7) raw462) (.mul jet58 jet21)) (.add (.mul jet6 jet184) (.mul jet3 jet152)))))) (.scale w7 (.add (.add (.add (.mul (.x 4) raw459) (.mul jet130 jet11)) (.add (.mul jet28 jet154) (.mul jet28 jet154))) (.add (.add (.mul (.x 4) raw459) (.mul jet130 jet11)) (.add (.mul jet28 jet154) (.mul jet28 jet154)))))) (.scale w8 (.add (.add (.add (.mul (.x 4) raw463) (.mul jet131 jet11)) (.add (.mul jet5 jet154) (.mul jet28 jet156))) (.add (.add (.mul (.x 6) raw459) (.mul jet130 jet12)) (.add (.mul jet28 jet156) (.mul jet5 jet154)))))) (.scale w9 (.add (.add (.add (.mul (.x 6) raw463) (.mul jet131 jet12)) (.add (.mul jet5 jet156) (.mul jet5 jet156))) (.add (.add (.mul (.x 6) raw463) (.mul jet131 jet12)) (.add (.mul jet5 jet156) (.mul jet5 jet156)))))))) (.scale negOne raw466)))
def raw468 : Step := (.wrap (.add (.add (.add jet442 (.scale w47 (.wrap jet450))) (.wrap raw455)) (.scale w47 (.wrap raw467))))
def data468 : Step.Table :=
  [(3,[(66,coef3732),(192,coef3733),(4161,coef3734),(8256,coef3735),(262146,coef3736),
     (262272,coef3737),(266241,coef3738),(270336,coef3739),(524352,coef3740),(786432,coef3741),
     (16777281,coef3742),(16781376,coef3743),(17039361,coef3744),(17043456,coef3745),(33554496,coef3746),
     (33816576,coef3747),(1073741889,coef3748),(1073745984,coef3749),(1074003969,coef3750),(1074008064,coef3751),
     (1090519104,coef3752),(1090781184,coef3753),(2147483712,coef3754),(2147745792,coef3755),(68719476801,coef3756),
     (68719480896,coef3757),(68719738881,coef176),(68719742976,w24),(68736254016,coef3758),(68736516096,coef3759),
     (69793218624,coef3760),(69793480704,coef3761),(137438953536,coef3762),(137439215616,coef3463)])]
def raw469 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet452) (.mul jet319 jet20)) (.add (.mul jet9 jet151) (.mul jet20 jet319))) (.add (.add (.mul (.x 1) jet338) (.mul jet155 jet9)) (.add (.mul jet19 jet319) (.mul jet9 jet155)))) (.add (.add (.mul (.x 2) jet357) (.mul jet102 jet10)) (.add (.mul jet38 jet226) (.mul jet10 jet102)))))
def raw470 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 1) jet338) (.mul jet155 jet9)) (.add (.mul jet19 jet319) (.mul jet9 jet155))) (.add (.add (.mul (.x 1) jet338) (.mul jet155 jet9)) (.add (.mul jet19 jet319) (.mul jet9 jet155))))) (.scale w4 (.add (.add (.add (.mul (.x 2) jet342) (.mul jet179 jet10)) (.add (.mul jet4 jet226) (.mul jet10 jet179))) (.add (.add (.mul (.x 2) jet342) (.mul jet179 jet10)) (.add (.mul jet4 jet226) (.mul jet10 jet179)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet343) (.mul jet154 jet10)) (.add (.mul jet28 jet226) (.mul jet10 jet154))) (.add (.add (.mul (.x 4) jet342) (.mul jet179 jet11)) (.add (.mul jet4 jet147) (.mul jet11 jet179)))))) (.scale w6 (.add (.add (.add (.mul (.x 3) jet353) (.mul jet184 jet22)) (.add (.mul jet3 jet225) (.mul jet22 jet184))) (.add (.add (.mul (.x 7) jet448) (.mul jet152 jet21)) (.add (.mul jet6 jet193) (.mul jet21 jet152)))))) (.scale w7 (.add (.add (.add (.mul (.x 4) jet343) (.mul jet154 jet11)) (.add (.mul jet28 jet147) (.mul jet11 jet154))) (.add (.add (.mul (.x 4) jet343) (.mul jet154 jet11)) (.add (.mul jet28 jet147) (.mul jet11 jet154)))))) (.scale w8 (.add (.add (.add (.mul (.x 4) jet344) (.mul jet156 jet11)) (.add (.mul jet5 jet147) (.mul jet11 jet156))) (.add (.add (.mul (.x 6) jet343) (.mul jet154 jet12)) (.add (.mul jet28 jet318) (.mul jet12 jet154)))))) (.scale w9 (.add (.add (.add (.mul (.x 6) jet344) (.mul jet156 jet12)) (.add (.mul jet5 jet318) (.mul jet12 jet156))) (.add (.add (.mul (.x 6) jet344) (.mul jet156 jet12)) (.add (.mul jet5 jet318) (.mul jet12 jet156)))))))) (.scale negOne raw469)))
def raw471 : Step := (.wrap (.scale w47 raw470))
def data471 : Step.Table :=
  [(0,[(0,coef1440)]),
   (1,[(262144,coef3763)]),
   (2,[(2,coef3764),(128,coef3646),(4097,coef3765),(8192,coef3766),(262208,coef68),
     (524288,coef363),(16777217,coef3767),(16781312,coef3768),(33554432,coef3769),(1073741825,coef3770),
     (1073745920,coef3771),(1090519040,coef3772),(2147483648,coef3773),(68719476737,coef3774),(68719480832,coef3221),
     (68736253952,coef2225),(69793218560,coef3774),(137438953472,coef3775)]),
   (3,[(66,coef3776),(192,coef905),(4161,coef3777),(8256,coef3778),(262146,coef3779),
     (262272,coef841),(266241,coef3780),(270336,coef3781),(524352,coef3782),(16777281,coef3783),
     (16781376,coef3784),(17039361,coef3785),(17043456,coef3786),(33554496,coef3787),(33816576,coef3788),
     (1073741889,coef3789),(1073745984,coef3790),(1074003969,coef3791),(1074008064,coef3792),(1090519104,coef3793),
     (1090781184,coef3794),(2147483712,coef3795),(2147745792,coef3796),(68719476801,coef3797),(68719480896,coef3798),
     (68719738881,coef33),(68719742976,coef3799),(68736254016,coef3800),(68736516096,coef3801),(69793218624,coef3802),
     (69793480704,coef3803),(137438953536,coef3804),(137439215616,coef3805)])]
def raw472 : Step := (.wrap (.add (.scale w1 jet450) (.scale w47 raw455)))
def data472 : Step.Table :=
  [(0,[(0,coef1463)]),
   (1,[(262144,coef3539)]),
   (3,[(66,coef3806),(192,coef3807),(4161,coef3808),(8256,coef3809),(262146,coef3543),
     (262272,coef3810),(266241,coef3811),(270336,coef3812),(524352,coef3813),(786432,coef3548),
     (16777281,coef3814),(16781376,coef3815),(17039361,coef3816),(17043456,coef3817),(33554496,coef3818),
     (33816576,coef3819),(1073741889,coef3820),(1073745984,coef3821),(1074003969,coef3822),(1074008064,coef3823),
     (1090519104,coef3824),(1090781184,coef3825),(2147483712,coef3826),(2147745792,coef3827),(68719476801,coef3828),
     (68719480896,coef3829),(68719738881,coef3830),(68719742976,coef3831),(68736254016,coef3832),(68736516096,coef3833),
     (69793218624,coef3834),(69793480704,coef3835),(137438953536,coef3836),(137439215616,coef3572)])]
def raw473 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet359) (.mul jet193 jet20)) (.add (.mul jet21 jet151) (.mul jet20 jet193))) (.add (.add (.mul (.x 1) jet353) (.mul jet184 jet9)) (.add (.mul jet3 jet319) (.mul jet9 jet184)))) (.add (.add (.mul (.x 2) jet354) (.mul jet186 jet10)) (.add (.mul jet35 jet226) (.mul jet10 jet186)))))
def raw474 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet359) (.mul jet193 jet20)) (.add (.mul jet21 jet151) (.mul jet20 jet193))) (.add (.add (.mul (.x 7) jet443) (.mul jet151 jet21)) (.add (.mul jet20 jet193) (.mul jet21 jet151))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet444) (.mul jet318 jet9)) (.add (.mul jet12 jet319) (.mul jet9 jet318))) (.add (.add (.mul (.x 6) jet452) (.mul jet319 jet12)) (.add (.mul jet9 jet318) (.mul jet12 jet319)))))) (.scale w0 (.add (.add (.add (.mul (.x 7) jet453) (.mul jet111 jet21)) (.add (.mul jet13 jet193) (.mul jet21 jet111))) (.add (.add (.mul (.x 8) jet359) (.mul jet193 jet13)) (.add (.mul jet21 jet111) (.mul jet13 jet193)))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet343) (.mul jet154 jet20)) (.add (.mul jet28 jet151) (.mul jet20 jet154))) (.add (.add (.mul (.x 4) jet446) (.mul jet153 jet11)) (.add (.mul jet2 jet147) (.mul jet11 jet153))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet448) (.mul jet152 jet9)) (.add (.mul jet6 jet319) (.mul jet9 jet152))) (.add (.add (.mul (.x 3) jet338) (.mul jet155 jet22)) (.add (.mul jet19 jet225) (.mul jet22 jet155)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) jet447) (.mul jet112 jet11)) (.add (.mul jet7 jet147) (.mul jet11 jet112))) (.add (.add (.mul (.x 8) jet343) (.mul jet154 jet13)) (.add (.mul jet28 jet111) (.mul jet13 jet154)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet353) (.mul jet184 jet8)) (.add (.mul jet3 jet330) (.mul jet8 jet184))) (.add (.add (.mul (.x 7) jet334) (.mul jet170 jet21)) (.add (.mul jet1 jet193) (.mul jet21 jet170)))))))) (.scale negOne raw473)))
def data474 : Step.Table :=
  [(0,[]),
   (1,[(1,coef159),(4096,coef1285),(16777216,coef1572),(1073741824,coef3837)]),
   (2,[(65,coef3838),(4160,coef3839),(262145,coef3840),(266240,coef3841),(16777280,coef3842),
     (17039360,coef1077),(1073741888,coef3843),(1074003968,coef3761),(68719476800,coef3844)])]
def raw475 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet443) (.mul jet151 jet22)) (.add (.mul jet20 jet225) (.mul jet22 jet151))) (.add (.add (.mul (.x 4) jet446) (.mul jet153 jet11)) (.add (.mul jet2 jet147) (.mul jet11 jet153)))) (.add (.add (.mul (.x 5) jet355) (.mul jet188 jet8)) (.add (.mul jet23 jet330) (.mul jet8 jet188)))))
def raw476 : Step := (.wrap (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet357) (.mul jet102 jet20)) (.add (.mul jet38 jet151) (.mul jet20 jet102))) (.add (.add (.mul (.x 1) jet355) (.mul jet188 jet9)) (.add (.mul jet23 jet319) (.mul jet9 jet188))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet368) (.mul jet98 jet20)) (.add (.mul jet39 jet151) (.mul jet20 jet98))) (.add (.add (.mul (.x 5) jet355) (.mul jet188 jet8)) (.add (.mul jet23 jet330) (.mul jet8 jet188)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet358) (.mul jet110 jet9)) (.add (.mul jet14 jet319) (.mul jet9 jet110))) (.add (.add (.mul (.x 8) jet357) (.mul jet102 jet13)) (.add (.mul jet38 jet111) (.mul jet13 jet102)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet356) (.mul jet108 jet22)) (.add (.mul jet40 jet225) (.mul jet22 jet108))) (.add (.add (.mul (.x 6) jet367) (.mul jet227 jet12)) (.add (.mul jet41 jet318) (.mul jet12 jet227)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet358) (.mul jet110 jet8)) (.add (.mul jet14 jet330) (.mul jet8 jet110))) (.add (.add (.mul (.x 8) jet368) (.mul jet98 jet13)) (.add (.mul jet39 jet111) (.mul jet13 jet98)))))))) (.scale negOne raw475)))
def data476 : Step.Table :=
  [(0,[]),
   (1,[(1,w1),(4096,coef3845),(16777216,coef3470),(1073741824,coef1423)]),
   (2,[(65,coef3846),(4160,coef3847),(262145,coef3848),(266240,coef3849),(16777280,coef3850),
     (17039360,coef3851),(1073741888,coef3852),(1074003968,coef3853),(68719476800,coef3854)])]
def raw477 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet453) (.mul jet111 jet22)) (.add (.mul jet13 jet225) (.mul jet22 jet111))) (.add (.add (.mul (.x 4) jet447) (.mul jet112 jet11)) (.add (.mul jet7 jet147) (.mul jet11 jet112)))) (.add (.add (.mul (.x 5) jet358) (.mul jet110 jet8)) (.add (.mul jet14 jet330) (.mul jet8 jet110)))))
def raw478 : Step := (.wrap (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet368) (.mul jet98 jet20)) (.add (.mul jet39 jet151) (.mul jet20 jet98))) (.add (.add (.mul (.x 5) jet355) (.mul jet188 jet8)) (.add (.mul jet23 jet330) (.mul jet8 jet188))))) (.scale w1 (.add (.add (.add (.mul (.x 2) jet354) (.mul jet186 jet10)) (.add (.mul jet35 jet226) (.mul jet10 jet186))) (.add (.add (.mul (.x 7) jet369) (.mul jet103 jet21)) (.add (.mul jet44 jet193) (.mul jet21 jet103)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet356) (.mul jet108 jet22)) (.add (.mul jet40 jet225) (.mul jet22 jet108))) (.add (.add (.mul (.x 6) jet367) (.mul jet227 jet12)) (.add (.mul jet41 jet318) (.mul jet12 jet227)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet358) (.mul jet110 jet8)) (.add (.mul jet14 jet330) (.mul jet8 jet110))) (.add (.add (.mul (.x 8) jet368) (.mul jet98 jet13)) (.add (.mul jet39 jet111) (.mul jet13 jet98)))))))) (.scale negOne raw477)))
def data478 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef3855),(4160,coef3856),(262145,coef2908),(266240,coef3176),(16777280,coef3857),
     (17039360,coef169),(1073741888,coef3858),(1074003968,coef69),(68719476800,coef3859)])]

theorem batch11 :
    ((((raw456.verify data456 &&
    raw457.verify data457) &&
    (raw458.verify data458 &&
    raw459.verify data459)) &&
    ((raw460.verify data460 &&
    raw461.verify data461) &&
    (raw462.verify data462 &&
    raw463.verify data463))) &&
    (((raw464.verify data464 &&
    raw465.verify data465) &&
    (raw468.verify data468 &&
    raw471.verify data471)) &&
    ((raw472.verify data472 &&
    raw474.verify data474) &&
    (raw476.verify data476 &&
    raw478.verify data478)))) = true := by
  decide +kernel

def jet456 : Step := raw456.supply data456 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch11))))
def jet457 : Step := raw457.supply data457 (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch11))))
def jet458 : Step := raw458.supply data458 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch11))))
def jet459 : Step := raw459.supply data459 (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch11))))
def jet460 : Step := raw460.supply data460 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch11))))
def jet461 : Step := raw461.supply data461 (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch11))))
def jet462 : Step := raw462.supply data462 (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch11))))
def jet463 : Step := raw463.supply data463 (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch11))))
def jet464 : Step := raw464.supply data464 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch11))))
def jet465 : Step := raw465.supply data465 (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch11))))
def jet468 : Step := raw468.supply data468 (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch11))))
def jet471 : Step := raw471.supply data471 (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch11))))
def jet472 : Step := raw472.supply data472 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch11))))
def jet474 : Step := raw474.supply data474 (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch11))))
def jet476 : Step := raw476.supply data476 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch11))))
def jet478 : Step := raw478.supply data478 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch11))))

end
end Ericksen.AppendixJ.Contact
