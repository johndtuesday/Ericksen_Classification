import AppendixJ.ClaspProofNodes09

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw449 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet443) (.mul jet151 jet20)) (.add (.mul jet20 jet151) (.mul jet20 jet151))) (.add (.add (.mul (.x 1) jet446) (.mul jet153 jet9)) (.add (.mul jet2 jet319) (.mul jet9 jet153)))) (.add (.add (.mul (.x 2) jet355) (.mul jet188 jet10)) (.add (.mul jet23 jet226) (.mul jet10 jet188)))))
def raw450 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.add (.mul (.x 0) jet443) (.mul jet151 jet20)) (.add (.mul jet20 jet151) (.mul jet20 jet151))) (.add (.add (.mul (.x 0) jet443) (.mul jet151 jet20)) (.add (.mul jet20 jet151) (.mul jet20 jet151))))) (.scale w17 (.add (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226))) (.add (.add (.mul (.x 2) jet366) (.mul jet226 jet10)) (.add (.mul jet10 jet226) (.mul jet10 jet226)))))) (.scale w5 (.add (.add (.add (.mul (.x 2) jet444) (.mul jet318 jet10)) (.add (.mul jet12 jet226) (.mul jet10 jet318))) (.add (.add (.mul (.x 6) jet366) (.mul jet226 jet12)) (.add (.mul jet10 jet318) (.mul jet12 jet226)))))) (.scale w18 (.add (.add (.add (.mul (.x 3) jet359) (.mul jet193 jet22)) (.add (.mul jet21 jet225) (.mul jet22 jet193))) (.add (.add (.mul (.x 7) jet365) (.mul jet225 jet21)) (.add (.mul jet22 jet193) (.mul jet21 jet225)))))) (.scale w19 (.add (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147))) (.add (.add (.mul (.x 4) jet445) (.mul jet147 jet11)) (.add (.mul jet11 jet147) (.mul jet11 jet147)))))) (.scale w20 (.add (.add (.add (.mul (.x 4) jet444) (.mul jet318 jet11)) (.add (.mul jet12 jet147) (.mul jet11 jet318))) (.add (.add (.mul (.x 6) jet445) (.mul jet147 jet12)) (.add (.mul jet11 jet318) (.mul jet12 jet147)))))) (.scale w21 (.add (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318))) (.add (.add (.mul (.x 6) jet444) (.mul jet318 jet12)) (.add (.mul jet12 jet318) (.mul jet12 jet318)))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) jet338) (.mul jet155 jet20)) (.add (.mul jet19 jet151) (.mul jet20 jet155))) (.add (.add (.mul (.x 1) jet446) (.mul jet153 jet9)) (.add (.mul jet2 jet319) (.mul jet9 jet153))))) (.scale w1 (.add (.add (.add (.mul (.x 0) jet334) (.mul jet170 jet20)) (.add (.mul jet1 jet151) (.mul jet20 jet170))) (.add (.add (.mul (.x 5) jet446) (.mul jet153 jet8)) (.add (.mul jet2 jet330) (.mul jet8 jet153)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) jet447) (.mul jet112 jet9)) (.add (.mul jet7 jet319) (.mul jet9 jet112))) (.add (.add (.mul (.x 8) jet338) (.mul jet155 jet13)) (.add (.mul jet19 jet111) (.mul jet13 jet155)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) jet344) (.mul jet156 jet22)) (.add (.mul jet5 jet225) (.mul jet22 jet156))) (.add (.add (.mul (.x 6) jet448) (.mul jet152 jet12)) (.add (.mul jet6 jet318) (.mul jet12 jet152)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) jet447) (.mul jet112 jet8)) (.add (.mul jet7 jet330) (.mul jet8 jet112))) (.add (.add (.mul (.x 8) jet334) (.mul jet170 jet13)) (.add (.mul jet1 jet111) (.mul jet13 jet170)))))))) (.scale negOne raw449)))
def data450 : Step.Table :=
  [(0,[(0,coef1463)]),
   (1,[(64,coef827),(262144,coef3539)]),
   (3,[(66,coef415),(192,coef3540),(4161,coef3541),(8256,coef3542),(262146,coef3543),
     (262272,coef3544),(266241,coef3545),(270336,coef3546),(524352,coef3547),(786432,coef3548),
     (16777281,coef3549),(16781376,coef3550),(17039361,coef3551),(17043456,coef3552),(33554496,coef3553),
     (33816576,coef3554),(1073741889,coef3555),(1073745984,coef3556),(1074003969,coef3557),(1074008064,coef3558),
     (1090519104,coef3559),(1090781184,coef3560),(2147483712,coef3561),(2147745792,coef3562),(68719476801,coef3563),
     (68719480896,coef3564),(68719738881,coef3565),(68719742976,coef3566),(68736254016,coef3567),(68736516096,coef3568),
     (69793218624,coef3569),(69793480704,coef3570),(137438953536,coef3571),(137439215616,coef3572)])]
def raw451 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet111) (.mul jet13 jet20)) (.add (.mul (.x 8) jet151) (.mul jet20 jet13)))) (.scale w13 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w14 (.add (.add (.mul (.x 2) jet318) (.mul jet12 jet10)) (.add (.mul (.x 6) jet226) (.mul jet10 jet12))))) (.scale w15 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w1 (.add (.add (.mul (.x 5) jet330) (.mul jet8 jet8)) (.add (.mul (.x 5) jet330) (.mul jet8 jet8))))) (.scale w16 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.zero)))
def data451 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1976)]),
   (2,[(2,coef2140),(128,coef3573),(4097,coef3574),(8192,coef3575),(262208,coef3576),
     (524288,w46),(16777217,coef3577),(16781312,coef419),(33554432,coef3578),(1073741825,coef3579),
     (1073745920,coef3580),(1090519040,coef3581),(2147483648,coef3582),(68719476737,coef3583),(68719480832,coef897),
     (68736253952,coef866)]),
   (3,[(66,coef3584),(192,coef3585),(4161,coef3586),(8256,coef3587),(262146,coef3588),
     (262272,coef3589),(266241,coef3590),(270336,coef3591),(524352,coef865),(786432,coef3592),
     (16777281,coef3593),(16781376,coef3594),(17039361,coef3595),(17043456,coef3596),(33554496,coef3597),
     (33816576,coef3598),(1073741889,coef3599),(1073745984,coef3600),(1074003969,coef3601),(1074008064,coef3602),
     (1090519104,coef3603),(1090781184,coef3604),(2147483712,coef3605),(2147745792,coef3606),(68719476801,coef3607),
     (68719480896,coef3608),(68719738881,coef3609),(68719742976,coef3610),(68736254016,coef3611),(68736516096,coef1269),
     (69793218624,coef3612),(69793480704,coef3613),(137438953536,coef3614)])]
def raw452 : Step := (.wrap (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) jet319) (.mul jet9 jet9)) (.add (.mul (.x 1) jet319) (.mul jet9 jet9)))) (.scale w4 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w6 (.add (.add (.mul (.x 3) jet193) (.mul jet21 jet22)) (.add (.mul (.x 7) jet225) (.mul jet22 jet21))))) (.scale w7 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w8 (.add (.add (.mul (.x 4) jet318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w9 (.add (.add (.mul (.x 6) jet318) (.mul jet12 jet12)) (.add (.mul (.x 6) jet318) (.mul jet12 jet12))))) (.zero)))
def data452 : Step.Table :=
  [(0,[(0,coef159)]),
   (1,[]),
   (2,[(2,coef3615),(4097,coef3616),(8192,coef3617),(16777217,coef3618),(16781312,w65),
     (33554432,coef815),(1073741825,coef3619),(1073745920,coef3620),(1090519040,coef421),(2147483648,coef2984),
     (68719480832,coef515),(68736253952,coef515),(137438953472,coef487)]),
   (3,[(66,coef3621),(4161,coef3622),(8256,coef3623),(262146,coef3624),(266241,coef3625),
     (270336,coef3626),(16777281,coef3627),(16781376,coef3628),(17039361,coef3629),(17043456,coef3630),
     (33554496,coef3631),(33816576,coef3632),(1073741889,coef3633),(1073745984,coef3634),(1074003969,coef3635),
     (1074008064,coef3636),(1090519104,coef3637),(1090781184,coef3638),(2147483712,coef3639),(2147745792,coef3635),
     (68719476801,coef3640),(68719480896,coef3641),(68719742976,coef326),(68736254016,coef3642),(68736516096,coef326),
     (69793218624,coef3643),(69793480704,coef3644),(137438953536,coef3645)])]
def raw453 : Step := (.wrap (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet330) (.mul jet8 jet20)) (.add (.mul (.x 5) jet151) (.mul jet20 jet8)))) (.scale w1 (.add (.add (.mul (.x 2) jet193) (.mul jet21 jet10)) (.add (.mul (.x 7) jet226) (.mul jet10 jet21))))) (.scale w3 (.add (.add (.mul (.x 3) jet318) (.mul jet12 jet22)) (.add (.mul (.x 6) jet225) (.mul jet22 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet111) (.mul jet13 jet8)) (.add (.mul (.x 8) jet330) (.mul jet8 jet13))))) (.scale w44 jet333)))
def data453 : Step.Table :=
  [(0,[]),
   (1,[(64,coef322)]),
   (2,[(2,coef417),(128,coef3646),(4097,coef3647),(8192,coef3648),(262208,coef141),
     (524288,coef176),(16777217,coef3649),(16781312,coef3650),(33554432,coef3651),(1073741825,coef3652),
     (1073745920,coef3653),(1090519040,coef3654),(2147483648,coef3655),(68719476737,coef2943),(68736253952,coef54),
     (69793218560,coef34)]),
   (3,[(66,coef3656),(192,coef3657),(4161,coef3658),(8256,coef3659),(262146,coef1815),
     (262272,coef3660),(266241,coef3661),(270336,coef3662),(524352,coef30),(786432,coef326),
     (16777281,coef3663),(16781376,coef3664),(17039361,coef3665),(17043456,coef3666),(33554496,coef3667),
     (33816576,coef3668),(1073741889,coef3669),(1073745984,coef3670),(1074003969,coef3671),(1074008064,coef3672),
     (1090519104,coef3673),(1090781184,coef3674),(2147483712,coef3675),(2147745792,coef3676),(68719476801,coef21),
     (68719480896,coef3677),(68719738881,coef3678),(68719742976,coef762),(68736254016,coef3679),(68736516096,coef3680),
     (69793218624,coef3681),(69793480704,coef452),(137438953536,coef3682)])]

theorem batch10 :
    ((raw450.verify data450 &&
    raw451.verify data451) &&
    (raw452.verify data452 &&
    raw453.verify data453)) = true := by
  decide +kernel

def jet450 : Step := raw450.supply data450 (Step.lhs (Step.lhs batch10))
def jet451 : Step := raw451.supply data451 (Step.rhs (Step.lhs batch10))
def jet452 : Step := raw452.supply data452 (Step.lhs (Step.rhs batch10))
def jet453 : Step := raw453.supply data453 (Step.rhs (Step.rhs batch10))

end
end Ericksen.AppendixJ.Contact
