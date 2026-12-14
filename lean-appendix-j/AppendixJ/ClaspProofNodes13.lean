import AppendixJ.ClaspProofNodes12

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw523 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet445) (.mul jet147 jet20)) (.add (.mul jet11 jet151) (.mul jet20 jet147))) (.add (.add (.mul (.x 4) jet443) (.mul jet151 jet11)) (.add (.mul jet20 jet147) (.mul jet11 jet151))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet365) (.mul jet225 jet9)) (.add (.mul jet22 jet319) (.mul jet9 jet225))) (.add (.add (.mul (.x 3) jet452) (.mul jet319 jet22)) (.add (.mul jet9 jet225) (.mul jet22 jet319)))))) (.scale w1 (.add (.add (.add (.mul (.x 4) jet453) (.mul jet111 jet11)) (.add (.mul jet13 jet147) (.mul jet11 jet111))) (.add (.add (.mul (.x 8) jet445) (.mul jet147 jet13)) (.add (.mul jet11 jet111) (.mul jet13 jet147)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet359) (.mul jet193 jet8)) (.add (.mul jet21 jet330) (.mul jet8 jet193))) (.add (.add (.mul (.x 7) jet451) (.mul jet330 jet21)) (.add (.mul jet8 jet193) (.mul jet21 jet330)))))) (.scale w47 jet522)))
def data523 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4019),(4096,coef4020),(16777216,coef4021),(1073741824,coef4019)]),
   (2,[(65,coef4022),(4160,coef4023),(262145,coef4024),(266240,coef4025),(16777280,coef4026),
     (17039360,coef4027),(1073741888,coef4028),(1074003968,coef4029),(68719476800,coef4030)])]
def raw524 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) jet451) (.mul jet330 jet22)) (.add (.mul jet8 jet225) (.mul jet22 jet330))) (.add (.add (.mul (.x 4) jet334) (.mul jet170 jet11)) (.add (.mul jet1 jet147) (.mul jet11 jet170)))) (.add (.add (.mul (.x 5) jet368) (.mul jet98 jet8)) (.add (.mul jet39 jet330) (.mul jet8 jet98)))))
def raw525 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.add (.mul (.x 0) jet358) (.mul jet110 jet20)) (.add (.mul jet14 jet151) (.mul jet20 jet110))) (.add (.add (.mul (.x 8) jet355) (.mul jet188 jet13)) (.add (.mul jet23 jet111) (.mul jet13 jet188))))) (.scale w13 (.add (.add (.add (.mul (.x 2) jet369) (.mul jet103 jet10)) (.add (.mul jet44 jet226) (.mul jet10 jet103))) (.add (.add (.mul (.x 2) jet369) (.mul jet103 jet10)) (.add (.mul jet44 jet226) (.mul jet10 jet103)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet519) (.mul jet107 jet10)) (.add (.mul jet29 jet226) (.mul jet10 jet107))) (.add (.add (.mul (.x 4) jet369) (.mul jet103 jet11)) (.add (.mul jet44 jet147) (.mul jet11 jet103)))))) (.scale w14 (.add (.add (.add (.mul (.x 2) jet356) (.mul jet108 jet10)) (.add (.mul jet40 jet226) (.mul jet10 jet108))) (.add (.add (.mul (.x 6) jet369) (.mul jet103 jet12)) (.add (.mul jet44 jet318) (.mul jet12 jet103)))))) (.scale w15 (.add (.add (.add (.mul (.x 4) jet519) (.mul jet107 jet11)) (.add (.mul jet29 jet147) (.mul jet11 jet107))) (.add (.add (.mul (.x 4) jet519) (.mul jet107 jet11)) (.add (.mul jet29 jet147) (.mul jet11 jet107)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet368) (.mul jet98 jet8)) (.add (.mul jet39 jet330) (.mul jet8 jet98))) (.add (.add (.mul (.x 5) jet368) (.mul jet98 jet8)) (.add (.mul jet39 jet330) (.mul jet8 jet98)))))) (.scale w16 (.add (.add (.add (.mul (.x 6) jet356) (.mul jet108 jet12)) (.add (.mul jet40 jet318) (.mul jet12 jet108))) (.add (.add (.mul (.x 6) jet356) (.mul jet108 jet12)) (.add (.mul jet40 jet318) (.mul jet12 jet108)))))))) (.scale negOne raw524)))
def raw526 : Step := (.save (.scale w47 raw525))
def raw527 : Step := (.wrap (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet445) (.mul jet147 jet20)) (.add (.mul jet11 jet151) (.mul jet20 jet147))) (.add (.add (.mul (.x 4) jet443) (.mul jet151 jet11)) (.add (.mul jet20 jet147) (.mul jet11 jet151))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet365) (.mul jet225 jet9)) (.add (.mul jet22 jet319) (.mul jet9 jet225))) (.add (.add (.mul (.x 3) jet452) (.mul jet319 jet22)) (.add (.mul jet9 jet225) (.mul jet22 jet319)))))) (.scale w0 (.add (.add (.add (.mul (.x 3) jet451) (.mul jet330 jet22)) (.add (.mul jet8 jet225) (.mul jet22 jet330))) (.add (.add (.mul (.x 5) jet365) (.mul jet225 jet8)) (.add (.mul jet22 jet330) (.mul jet8 jet225)))))) (.add (.scale w1 jet522) (.scale w1 raw526))))
def data527 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4031),(4096,coef3860),(16777216,coef4032),(1073741824,coef4031)]),
   (2,[(65,coef4033),(4160,coef4034),(262145,coef4024),(266240,coef4035),(16777280,coef4036),
     (17039360,coef4037),(1073741888,coef4038),(1074003968,coef4039),(68719476800,coef4040)])]
def raw528 : Step := (.wrap (.add (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet365) (.mul jet225 jet20)) (.add (.mul jet22 jet151) (.mul jet20 jet225))) (.add (.add (.mul (.x 3) jet443) (.mul jet151 jet22)) (.add (.mul jet20 jet225) (.mul jet22 jet151))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet445) (.mul jet147 jet9)) (.add (.mul jet11 jet319) (.mul jet9 jet147))) (.add (.add (.mul (.x 4) jet452) (.mul jet319 jet11)) (.add (.mul jet9 jet147) (.mul jet11 jet319)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) jet444) (.mul jet318 jet9)) (.add (.mul jet12 jet319) (.mul jet9 jet318))) (.add (.add (.mul (.x 6) jet452) (.mul jet319 jet12)) (.add (.mul jet9 jet318) (.mul jet12 jet319)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) jet453) (.mul jet111 jet22)) (.add (.mul jet13 jet225) (.mul jet22 jet111))) (.add (.add (.mul (.x 8) jet365) (.mul jet225 jet13)) (.add (.mul jet22 jet111) (.mul jet13 jet225)))))) (.scale w46 jet514)))
def data528 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4041),(16777216,coef4041)]),
   (2,[(65,coef4042),(4160,coef4043),(262145,coef4044),(266240,coef4045),(16777280,coef4046),
     (17039360,coef4047),(1073741888,coef4048),(1074003968,coef4049),(68719476800,coef4050)])]
def raw529 : Step := (.wrap (.add (.zero) (.scale w1 jet471)))
def data529 : Step.Table :=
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
def raw530 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet443) (.mul jet151 jet20)) (.add (.mul jet20 jet151) (.mul jet20 jet151))) (.add (.add (.mul (.x 0) jet443) (.mul jet151 jet20)) (.add (.mul jet20 jet151) (.mul jet20 jet151))))) (.scale w17 (.add (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226))) (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet444) (.mul jet318 jet10)) (.add (.mul jet12 jet226) (.mul jet10 jet318))) (.add (.add (.mul (.x 6) jet366) (.mul jet226 jet12)) (.add (.mul jet10 jet318) (.mul jet12 jet226)))))) (.scale w18 (.add (.add (.add (.mul (.x 3) jet359) (.mul jet193 jet22)) (.add (.mul jet21 jet225) (.mul jet22 jet193))) (.add (.add (.mul (.x 7) jet365) (.mul jet225 jet21)) (.add (.mul jet22 jet193) (.mul jet21 jet225)))))) (.scale w19 (.add (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147))) (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147)))))) (.scale w20 (.add (.add (.add (.mul (.x 4) jet444) (.mul jet318 jet11)) (.add (.mul jet12 jet147) (.mul jet11 jet318))) (.add (.add (.mul (.x 6) jet445) (.mul jet147 jet12)) (.add (.mul jet11 jet318) (.mul jet12 jet147)))))) (.scale w21 (.add (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318))) (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318)))))) (.zero)))
def data530 : Step.Table :=
  [(0,[(0,coef3014)]),
   (1,[(262144,coef3702)]),
   (2,[(2,coef4051),(128,coef4052),(4097,coef4053),(8192,coef4054),(262208,coef4055),
     (524288,coef763),(16777217,coef4056),(16781312,coef4057),(33554432,coef4058),(1073741825,coef4059),
     (1073745920,coef4060),(1090519040,coef4061),(2147483648,coef4062),(68719476737,coef4063),(68719480832,coef2906),
     (68736253952,coef4064),(69793218560,coef1630),(137438953472,coef4065)]),
   (3,[(66,coef4066),(192,coef4067),(4161,coef4068),(8256,coef4069),(262146,coef4070),
     (262272,coef4071),(266241,coef4072),(270336,coef4073),(524352,coef3178),(786432,coef4074),
     (16777281,coef4075),(16781376,coef4076),(17039361,coef4077),(17043456,coef4078),(33554496,coef4079),
     (33816576,coef4080),(1073741889,coef4081),(1073745984,coef4082),(1074003969,coef4083),(1074008064,coef4084),
     (1090519104,coef4085),(1090781184,coef4086),(2147483712,coef4087),(2147745792,coef4088),(68719476801,coef4089),
     (68719480896,coef4090),(68719738881,coef4091),(68719742976,coef4092),(68736254016,coef4093),(68736516096,coef1193),
     (69793218624,coef4094),(69793480704,coef4095),(137438953536,coef4096),(137439215616,coef4097)])]
def raw531 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 1) jet453) (.mul jet111 jet9)) (.add (.mul jet13 jet319) (.mul jet9 jet111))) (.add (.add (.mul (.x 8) jet452) (.mul jet319 jet13)) (.add (.mul jet9 jet111) (.mul jet13 jet319))))) (.scale w2 (.add (.add (.add (.mul (.x 2) jet365) (.mul jet225 jet10)) (.add (.mul jet22 jet226) (.mul jet10 jet225))) (.add (.add (.mul (.x 3) jet366) (.mul jet226 jet22)) (.add (.mul jet10 jet225) (.mul jet22 jet226)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet444) (.mul jet318 jet22)) (.add (.mul jet12 jet225) (.mul jet22 jet318))) (.add (.add (.mul (.x 6) jet365) (.mul jet225 jet12)) (.add (.mul jet22 jet318) (.mul jet12 jet225)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet453) (.mul jet111 jet8)) (.add (.mul jet13 jet330) (.mul jet8 jet111))) (.add (.add (.mul (.x 8) jet451) (.mul jet330 jet13)) (.add (.mul jet8 jet111) (.mul jet13 jet330)))))) (.scale w44 jet501)))
def data531 : Step.Table :=
  [(0,[]),
   (1,[(64,coef321)]),
   (2,[(2,coef4098),(128,coef4099),(4097,coef4100),(8192,coef4101),(262208,coef4102),
     (16777217,coef4103),(16781312,coef4104),(33554432,coef4105),(1073741825,coef4106),(1073745920,coef4107),
     (1090519040,coef4108),(2147483648,coef4109),(68719476737,coef176),(68719480832,w24),(68736253952,coef1543)]),
   (3,[(66,coef4110),(192,coef4111),(4161,coef4112),(8256,coef4113),(262146,coef4114),
     (262272,coef4115),(266241,coef4116),(270336,coef4117),(524352,coef4118),(786432,coef230),
     (16777281,coef4119),(16781376,coef4120),(17039361,coef4121),(17043456,coef4122),(33554496,coef4123),
     (33816576,coef4124),(1073741889,coef4125),(1073745984,coef4126),(1074003969,coef4127),(1074008064,coef4128),
     (1090519104,coef4129),(1090781184,coef4130),(2147483712,coef4131),(2147745792,coef4132),(68719476801,coef4133),
     (68719480896,coef4134),(68719738881,coef4135),(68719742976,coef4136),(68736254016,coef4137),(68736516096,coef4138),
     (69793218624,coef4139),(69793480704,coef4140),(137438953536,coef4141)])]
def raw532 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) jet451) (.mul jet330 jet9)) (.add (.mul jet8 jet319) (.mul jet9 jet330))) (.add (.add (.mul (.x 5) jet452) (.mul jet319 jet8)) (.add (.mul jet9 jet330) (.mul jet8 jet319))))) (.scale w28 (.add (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226))) (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet445) (.mul jet147 jet10)) (.add (.mul jet11 jet226) (.mul jet10 jet147))) (.add (.add (.mul (.x 4) jet366) (.mul jet226 jet11)) (.add (.mul jet10 jet147) (.mul jet11 jet226)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) jet444) (.mul jet318 jet10)) (.add (.mul jet12 jet226) (.mul jet10 jet318))) (.add (.add (.mul (.x 6) jet366) (.mul jet226 jet12)) (.add (.mul jet10 jet318) (.mul jet12 jet226)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147))) (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318))) (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) jet453) (.mul jet111 jet13)) (.add (.mul jet13 jet111) (.mul jet13 jet111))) (.add (.add (.mul (.x 8) jet453) (.mul jet111 jet13)) (.add (.mul jet13 jet111) (.mul jet13 jet111)))))) (.zero)))
def data532 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1041)]),
   (2,[(2,coef2928),(128,coef4142),(4097,coef4143),(8192,coef4144),(262208,coef4145),
     (524288,coef1235),(16777217,coef4146),(16781312,coef4147),(33554432,coef4148),(1073741825,coef4149),
     (1073745920,coef4150),(1090519040,coef4151),(2147483648,coef4152),(68719476737,coef217),(68719480832,coef1440),
     (68736253952,coef163),(69793218560,coef303)]),
   (3,[(66,coef4153),(192,coef4154),(4161,coef4155),(8256,coef4156),(262146,coef4157),
     (262272,coef4158),(266241,coef4159),(270336,coef4160),(524352,coef4161),(786432,coef1707),
     (16777281,coef4162),(16781376,coef4163),(17039361,coef4164),(17043456,coef4165),(33554496,coef4166),
     (33816576,coef4167),(1073741889,coef4168),(1073745984,coef4169),(1074003969,coef4170),(1074008064,coef4171),
     (1090519104,coef4172),(1090781184,coef4173),(2147483712,coef4174),(2147745792,coef4175),(68719476801,coef4176),
     (68719480896,coef4177),(68719738881,coef387),(68719742976,coef4178),(68736254016,coef4179),(68736516096,coef1235),
     (69793218624,coef4180),(69793480704,coef4181),(137438953536,coef4182)])]
def raw533 : Step := (.wrap (.add (.add (.add (.add (.scale w25 (.add (.add (.add (.mul (.x 0) jet445) (.mul jet147 jet20)) (.add (.mul jet11 jet151) (.mul jet20 jet147))) (.add (.add (.mul (.x 4) jet443) (.mul jet151 jet11)) (.add (.mul jet20 jet147) (.mul jet11 jet151))))) (.scale w24 (.add (.add (.add (.mul (.x 0) jet444) (.mul jet318 jet20)) (.add (.mul jet12 jet151) (.mul jet20 jet318))) (.add (.add (.mul (.x 6) jet443) (.mul jet151 jet12)) (.add (.mul jet20 jet318) (.mul jet12 jet151)))))) (.scale w25 (.add (.add (.add (.mul (.x 1) jet359) (.mul jet193 jet9)) (.add (.mul jet21 jet319) (.mul jet9 jet193))) (.add (.add (.mul (.x 7) jet452) (.mul jet319 jet21)) (.add (.mul jet9 jet193) (.mul jet21 jet319)))))) (.scale w26 (.add (.add (.add (.mul (.x 5) jet359) (.mul jet193 jet8)) (.add (.mul jet21 jet330) (.mul jet8 jet193))) (.add (.add (.mul (.x 7) jet451) (.mul jet330 jet21)) (.add (.mul jet8 jet193) (.mul jet21 jet330)))))) (.scale w49 jet522)))
def data533 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef4183),(16777216,coef4183),(1073741824,coef4184)]),
   (2,[(4160,coef4185),(16777280,coef4186),(1073741888,coef4187),(1074003968,coef4188),(68719476800,coef3029)])]
def raw534 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) jet359) (.mul jet193 jet20)) (.add (.mul jet21 jet151) (.mul jet20 jet193))) (.add (.add (.mul (.x 7) jet443) (.mul jet151 jet21)) (.add (.mul jet20 jet193) (.mul jet21 jet151))))) (.scale w1 (.add (.add (.add (.mul (.x 1) jet444) (.mul jet318 jet9)) (.add (.mul jet12 jet319) (.mul jet9 jet318))) (.add (.add (.mul (.x 6) jet452) (.mul jet319 jet12)) (.add (.mul jet9 jet318) (.mul jet12 jet319)))))) (.scale w1 (.add (.add (.add (.mul (.x 3) jet453) (.mul jet111 jet22)) (.add (.mul jet13 jet225) (.mul jet22 jet111))) (.add (.add (.mul (.x 8) jet365) (.mul jet225 jet13)) (.add (.mul jet22 jet111) (.mul jet13 jet225)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet444) (.mul jet318 jet8)) (.add (.mul jet12 jet330) (.mul jet8 jet318))) (.add (.add (.mul (.x 6) jet451) (.mul jet330 jet12)) (.add (.mul jet8 jet318) (.mul jet12 jet330)))))) (.scale w1 jet514)))
def data534 : Step.Table :=
  [(0,[]),
   (1,[(1,coef4189),(4096,coef4190),(16777216,coef4191),(1073741824,coef4189)]),
   (2,[(65,coef2352),(4160,coef4192),(262145,coef439),(266240,coef4193),(16777280,coef4194),
     (17039360,coef4195),(1073741888,coef4196),(1074003968,coef4197),(68719476800,coef4198)])]

theorem batch13 :
    (((raw523.verify data523 &&
    raw527.verify data527) &&
    (raw528.verify data528 &&
    raw529.verify data529)) &&
    ((raw530.verify data530 &&
    raw531.verify data531) &&
    (raw532.verify data532 &&
    (raw533.verify data533 &&
    raw534.verify data534)))) = true := by
  decide +kernel

def jet523 : Step := raw523.supply data523 (Step.lhs (Step.lhs (Step.lhs batch13)))
def jet527 : Step := raw527.supply data527 (Step.rhs (Step.lhs (Step.lhs batch13)))
def jet528 : Step := raw528.supply data528 (Step.lhs (Step.rhs (Step.lhs batch13)))
def jet529 : Step := raw529.supply data529 (Step.rhs (Step.rhs (Step.lhs batch13)))
def jet530 : Step := raw530.supply data530 (Step.lhs (Step.lhs (Step.rhs batch13)))
def jet531 : Step := raw531.supply data531 (Step.rhs (Step.lhs (Step.rhs batch13)))
def jet532 : Step := raw532.supply data532 (Step.lhs (Step.rhs (Step.rhs batch13)))
def jet533 : Step := raw533.supply data533 (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch13))))
def jet534 : Step := raw534.supply data534 (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch13))))

end
end Ericksen.AppendixJ.Contact
