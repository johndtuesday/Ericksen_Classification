import AppendixJ.ClaspProofNodes05

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw307 : Step := (.save (.add (.add (.add (.mul (.x 3) jet233) (.mul jet8 jet41)) (.add (.mul (.x 4) jet244) (.mul jet1 jet29))) (.add (.mul (.x 5) jet79) (.mul jet39 jet39))))
def raw308 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet136) (.mul jet14 jet23)) (.add (.mul (.x 8) jet90) (.mul jet23 jet14)))) (.scale w13 (.add (.add (.mul (.x 2) jet94) (.mul jet44 jet44)) (.add (.mul (.x 2) jet94) (.mul jet44 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) jet257) (.mul jet29 jet44)) (.add (.mul (.x 4) jet94) (.mul jet44 jet29))))) (.scale w14 (.add (.add (.mul (.x 2) jet125) (.mul jet40 jet44)) (.add (.mul (.x 6) jet94) (.mul jet44 jet40))))) (.scale w15 (.add (.add (.mul (.x 4) jet257) (.mul jet29 jet29)) (.add (.mul (.x 4) jet257) (.mul jet29 jet29))))) (.scale w1 (.add (.add (.mul (.x 5) jet79) (.mul jet39 jet39)) (.add (.mul (.x 5) jet79) (.mul jet39 jet39))))) (.scale w16 (.add (.add (.mul (.x 6) jet125) (.mul jet40 jet40)) (.add (.mul (.x 6) jet125) (.mul jet40 jet40))))))) (.scale negOne raw307)))
def raw309 : Step := (.save (.scale w47 raw308))
def data309 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef677),(128,coef2731),(4097,coef2732),(8192,coef2733),(262208,coef2734),
     (524288,coef1275),(16777217,coef2735),(16781312,coef2736),(33554432,coef2737),(1073741825,coef305),
     (1073745920,coef2738),(1090519040,coef2739),(2147483648,coef1771)]),
   (3,[(66,coef2740),(192,coef2741),(4161,coef2742),(8256,coef2743),(262146,coef410),
     (262272,coef2744),(266241,coef2745),(270336,coef2746),(524352,coef2747),(16777281,coef2748),
     (16781376,coef2749),(17039361,coef2750),(17043456,coef2751),(33554496,coef2752),(33816576,coef2753),
     (1073741889,coef2754),(1073745984,coef2755),(1074003969,coef2756),(1074008064,coef2757),(1090519104,coef2758),
     (1090781184,coef2759),(2147483712,coef2760),(2147745792,coef2761),(68719476801,coef2762),(68719480896,coef2763),
     (68719738881,coef2764),(68719742976,coef2765),(68736254016,coef2766),(68736516096,coef2767),(69793218624,coef2768),
     (69793480704,coef2769),(137438953536,coef2770)])]
def raw310 : Step := (.save (.add (.zero) (.scale w1 raw309)))
def data310 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef677),(128,coef2731),(4097,coef2732),(8192,coef2733),(262208,coef2734),
     (524288,coef1275),(16777217,coef2735),(16781312,coef2736),(33554432,coef2737),(1073741825,coef305),
     (1073745920,coef2738),(1090519040,coef2739),(2147483648,coef1771)]),
   (3,[(66,coef2740),(192,coef2741),(4161,coef2742),(8256,coef2743),(262146,coef410),
     (262272,coef2744),(266241,coef2745),(270336,coef2746),(524352,coef2747),(16777281,coef2748),
     (16781376,coef2749),(17039361,coef2750),(17043456,coef2751),(33554496,coef2752),(33816576,coef2753),
     (1073741889,coef2754),(1073745984,coef2755),(1074003969,coef2756),(1074008064,coef2757),(1090519104,coef2758),
     (1090781184,coef2759),(2147483712,coef2760),(2147745792,coef2761),(68719476801,coef2762),(68719480896,coef2763),
     (68719738881,coef2764),(68719742976,coef2765),(68736254016,coef2766),(68736516096,coef2767),(69793218624,coef2768),
     (69793480704,coef2769),(137438953536,coef2770)])]
def raw311 : Step := (.save (.add (.zero) (.scale w1 jet260)))
def data311 : Step.Table :=
  [(0,[]),
   (1,[(64,coef2370)]),
   (2,[(2,coef2371),(128,coef2372),(4097,coef2373),(8192,coef2374),(262208,coef2375),
     (524288,coef347),(16777217,coef2376),(16781312,coef2377),(33554432,coef2378),(1073741825,coef2379),
     (1073745920,coef2380),(1090519040,coef2381),(2147483648,coef2382),(68719476737,w44),(68719480832,coef1490),
     (68736253952,coef324),(69793218560,coef934),(137438953472,coef85)])]
def raw312 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet212) (.mul jet22 jet44)) (.add (.mul (.x 3) jet243) (.mul jet10 jet41)))) (.scale w24 (.add (.add (.mul (.x 2) jet249) (.mul jet21 jet44)) (.add (.mul (.x 7) jet243) (.mul jet10 jet35))))) (.zero)))
def data312 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[])]
def raw313 : Step := (.save (.add (.zero) (.scale w1 jet247)))
def data313 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef176),(4160,coef2216),(262145,coef2217),(266240,coef1566),(16777280,coef2218),
     (1073741888,coef2219),(68719476800,coef2220)])]
def raw314 : Step := (.save (.add (.zero) (.scale w1 jet302)))
def data314 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef2653),(4097,coef2654),(8192,coef2655),(262208,coef2656),
     (524288,coef837),(16777217,coef2657),(16781312,coef2658),(33554432,coef2659),(1073741825,coef2660),
     (1073745920,coef2661),(1090519040,coef2662),(2147483648,coef2663)])]
def raw315 : Step := (.save (.add (.add (.add (.add (.mul (.x 6) jet250) (.mul jet111 jet40)) (.add (.mul jet13 jet215) (.mul jet12 jet138))) (.add (.add (.mul (.x 7) jet262) (.mul jet112 jet35)) (.add (.mul jet7 jet249) (.mul jet21 jet140)))) (.add (.add (.mul (.x 8) raw314) (.mul jet110 jet14)) (.add (.mul jet14 jet138) (.mul jet13 jet136)))))
def raw316 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.add (.mul (.x 1) raw310) (.mul jet98 jet38)) (.add (.mul jet39 jet214) (.mul jet9 jet79))) (.add (.add (.mul (.x 5) raw311) (.mul jet102 jet39)) (.add (.mul jet38 jet233) (.mul jet8 jet203))))) (.scale w28 (.add (.add (.add (.mul (.x 2) raw312) (.mul jet103 jet44)) (.add (.mul jet44 jet243) (.mul jet10 jet94))) (.add (.add (.mul (.x 2) raw312) (.mul jet103 jet44)) (.add (.mul jet44 jet243) (.mul jet10 jet94)))))) (.scale w29 (.add (.add (.add (.mul (.x 2) jet263) (.mul jet107 jet44)) (.add (.mul jet29 jet243) (.mul jet10 jet257))) (.add (.add (.mul (.x 4) raw312) (.mul jet103 jet29)) (.add (.mul jet44 jet213) (.mul jet11 jet94)))))) (.scale w30 (.add (.add (.add (.mul (.x 2) raw313) (.mul jet108 jet44)) (.add (.mul jet40 jet243) (.mul jet10 jet125))) (.add (.add (.mul (.x 6) raw312) (.mul jet103 jet40)) (.add (.mul jet44 jet215) (.mul jet12 jet94)))))) (.scale w31 (.add (.add (.add (.mul (.x 4) jet263) (.mul jet107 jet29)) (.add (.mul jet29 jet213) (.mul jet11 jet257))) (.add (.add (.mul (.x 4) jet263) (.mul jet107 jet29)) (.add (.mul jet29 jet213) (.mul jet11 jet257)))))) (.scale w32 (.add (.add (.add (.mul (.x 6) raw313) (.mul jet108 jet40)) (.add (.mul jet40 jet215) (.mul jet12 jet125))) (.add (.add (.mul (.x 6) raw313) (.mul jet108 jet40)) (.add (.mul jet40 jet215) (.mul jet12 jet125)))))) (.scale w1 (.add (.add (.add (.mul (.x 8) raw314) (.mul jet110 jet14)) (.add (.mul jet14 jet138) (.mul jet13 jet136))) (.add (.add (.mul (.x 8) raw314) (.mul jet110 jet14)) (.add (.mul jet14 jet138) (.mul jet13 jet136)))))))) (.scale negOne raw315)))
def data316 : Step.Table :=
  [(3,[(66,coef2771),(192,coef2772),(4161,coef2773),(8256,coef2774),(262146,coef2224),
     (262272,coef2775),(266241,coef2776),(270336,coef2777),(524352,coef2778),(786432,coef138),
     (16777281,coef2779),(16781376,coef2780),(17039361,coef2781),(17043456,coef2782),(33554496,coef2783),
     (33816576,coef2784),(1073741889,coef2785),(1073745984,coef2786),(1074003969,coef2787),(1074008064,coef2788),
     (1090519104,coef2789),(1090781184,coef2790),(2147483712,coef2791),(2147745792,coef2792),(68719476801,coef2793),
     (68719480896,coef2794),(68719738881,coef2795),(68719742976,coef2796),(68736254016,coef2797),(68736516096,coef2798),
     (69793218624,coef2799),(69793480704,coef2800),(137438953536,coef2801)])]
def raw317 : Step := (.save (.add (.add (.add (.add (.add (.scale w60 (.wrap jet265)) (.wrap jet291)) (.scale w47 (.wrap jet297))) (.scale w47 jet301)) jet306) (.wrap raw316)))
def raw318 : Step := (.save (.add (.add (.scale w0 (.add (.mul (.x 1) jet12) (.mul (.x 6) jet9))) (.scale w0 (.add (.mul (.x 5) jet12) (.mul (.x 6) jet8)))) (.zero)))
def data318 : Step.Table :=
  [(0,[]),
   (1,[(1073741824,coef159)]),
   (2,[(1073741888,coef2802)])]
def raw319 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.mul (.x 1) jet9) (.mul (.x 1) jet9))) (.scale w4 (.add (.mul (.x 2) jet10) (.mul (.x 2) jet10)))) (.scale w5 (.add (.mul (.x 2) jet11) (.mul (.x 4) jet10)))) (.scale w6 (.add (.mul (.x 3) jet21) (.mul (.x 7) jet22)))) (.scale w7 (.add (.mul (.x 4) jet11) (.mul (.x 4) jet11)))) (.scale w8 (.add (.mul (.x 4) jet12) (.mul (.x 6) jet11)))) (.scale w9 (.add (.mul (.x 6) jet12) (.mul (.x 6) jet12)))) (.zero)))
def data319 : Step.Table :=
  [(0,[(0,w0)]),
   (1,[]),
   (2,[(2,coef2803),(4097,coef132),(8192,w65),(16777217,coef128),(16781312,w65),
     (33554432,w68),(1073741825,coef2804),(1073745920,coef2805),(1090519040,coef2806),(2147483648,coef2807),
     (68719480832,coef56),(68736253952,coef56),(137438953472,coef2808)]),
   (3,[(66,coef2809),(4161,coef2810),(8256,coef2811),(262146,coef400),(266241,coef131),
     (270336,coef2812),(16777281,coef2813),(16781376,coef130),(17039361,coef2814),(17043456,coef890),
     (33554496,coef2815),(33816576,coef2816),(1073741889,coef2817),(1073745984,coef2818),(1074003969,coef2819),
     (1074008064,coef2820),(1090519104,coef2821),(1090781184,coef2822),(2147483712,coef2823),(2147745792,coef2824),
     (68719476801,coef865),(68719480896,coef2825),(68736254016,coef2826),(69793218624,coef865),(69793480704,coef291),
     (137438953536,coef2827)])]
def raw320 : Step := (.save (.add (.add (.add (.mul (.x 0) jet193) (.mul jet21 jet20)) (.add (.mul (.x 1) jet184) (.mul jet3 jet9))) (.add (.mul (.x 2) jet186) (.mul jet35 jet10))))
def raw321 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet193) (.mul jet21 jet20)) (.add (.mul (.x 7) jet151) (.mul jet20 jet21)))) (.scale w2 (.add (.add (.mul (.x 1) raw318) (.mul jet12 jet9)) (.add (.mul (.x 6) raw319) (.mul jet9 jet12))))) (.scale w0 (.add (.add (.mul (.x 7) jet111) (.mul jet13 jet21)) (.add (.mul (.x 8) jet193) (.mul jet21 jet13))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet154) (.mul jet28 jet20)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11)))) (.scale w2 (.add (.add (.mul (.x 1) jet152) (.mul jet6 jet9)) (.add (.mul (.x 3) jet155) (.mul jet19 jet22))))) (.scale w1 (.add (.add (.mul (.x 4) jet112) (.mul jet7 jet11)) (.add (.mul (.x 8) jet154) (.mul jet28 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) jet184) (.mul jet3 jet8)) (.add (.mul (.x 7) jet170) (.mul jet1 jet21))))))) (.scale negOne raw320)))
def data321 : Step.Table :=
  [(0,[]),
   (1,[(1,w0),(4096,coef1572),(16777216,coef519),(1073741824,coef1286)]),
   (2,[(65,coef510),(4160,coef2828),(262145,coef302),(266240,coef1286),(16777280,coef2829),
     (1073741888,coef2830),(1074003968,coef231),(68719476800,coef2831)])]
def raw322 : Step := (.save (.add (.add (.add (.mul (.x 3) jet151) (.mul jet20 jet22)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11))) (.add (.mul (.x 5) jet188) (.mul jet23 jet8))))
def raw323 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet102) (.mul jet38 jet20)) (.add (.mul (.x 1) jet188) (.mul jet23 jet9)))) (.scale w1 (.add (.add (.mul (.x 0) jet98) (.mul jet39 jet20)) (.add (.mul (.x 5) jet188) (.mul jet23 jet8))))) (.scale w2 (.add (.add (.mul (.x 1) jet110) (.mul jet14 jet9)) (.add (.mul (.x 8) jet102) (.mul jet38 jet13))))) (.scale w3 (.add (.add (.mul (.x 3) jet108) (.mul jet40 jet22)) (.add (.mul (.x 6) jet227) (.mul jet41 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet110) (.mul jet14 jet8)) (.add (.mul (.x 8) jet98) (.mul jet39 jet13))))))) (.scale negOne raw322)))
def data323 : Step.Table :=
  [(0,[]),
   (1,[(1,w47),(4096,coef2832),(16777216,coef236),(1073741824,coef1452)]),
   (2,[(65,coef2833),(4160,coef2834),(262145,coef176),(266240,coef1237),(16777280,coef721),
     (17039360,coef2835),(1073741888,coef2836),(1074003968,coef2837),(68719476800,coef2838)])]
def raw324 : Step := (.save (.add (.add (.add (.mul (.x 3) jet111) (.mul jet13 jet22)) (.add (.mul (.x 4) jet112) (.mul jet7 jet11))) (.add (.mul (.x 5) jet110) (.mul jet14 jet8))))
def raw325 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet98) (.mul jet39 jet20)) (.add (.mul (.x 5) jet188) (.mul jet23 jet8)))) (.scale w1 (.add (.add (.mul (.x 2) jet186) (.mul jet35 jet10)) (.add (.mul (.x 7) jet103) (.mul jet44 jet21))))) (.scale w3 (.add (.add (.mul (.x 3) jet108) (.mul jet40 jet22)) (.add (.mul (.x 6) jet227) (.mul jet41 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet110) (.mul jet14 jet8)) (.add (.mul (.x 8) jet98) (.mul jet39 jet13))))))) (.scale negOne raw324)))
def data325 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef2839),(4160,coef2840),(262145,coef176),(266240,coef169),(16777280,coef2841),
     (1073741888,coef2842),(68719476800,coef2843)])]
def raw326 : Step := (.save (.add (.add (.mul (.x 0) jet101) (.mul (.x 1) jet47)) (.mul (.x 2) jet202)))
def raw327 : Step := (.save (.add (.add (.add (.add (.add (.wrap raw321) (.wrap raw323)) (.scale w47 (.wrap raw325))) raw326) (.scale w57 (.wrap jet176))) (.scale w52 (.wrap jet163))))
def data327 : Step.Table :=
  [(0,[]),
   (1,[(1,coef159),(4096,coef519),(16777216,coef58),(1073741824,w0)]),
   (2,[(4160,coef1453),(262145,coef306),(266240,coef159),(16777280,coef2844),(17039360,coef794),
     (1073741888,coef141),(1074003968,coef36),(68719476800,coef2845)])]
def raw328 : Step := (.save (.add (.add (.mul (.x 6) raw327) (.mul (.x 7) jet160)) (.mul (.x 8) jet224)))
def raw329 : Step := (.wrap (.add (.add (.wrap jet211) (.scale negOne (.wrap raw317))) (.scale negOne raw328)))
def data329 : Step.Table :=
  [(3,[(66,coef2846),(192,coef2847),(4161,coef2848),(8256,coef2849),(262146,coef1707),
     (262272,coef2850),(266241,coef2851),(270336,coef2852),(524352,coef2853),(786432,coef837),
     (16777281,coef2854),(16781376,coef2855),(17039361,coef2856),(17043456,coef2857),(33554496,coef2858),
     (33816576,coef2859),(1073741889,coef2860),(1073745984,coef2861),(1074003969,coef2862),(1074008064,coef2863),
     (1090519104,coef2864),(1090781184,coef2865),(2147483712,coef2866),(2147745792,coef2867),(68719476801,coef2868),
     (68719480896,coef2869),(68719738881,coef2870),(68719742976,coef2871),(68736254016,coef2872),(68736516096,coef2873),
     (69793218624,coef2874),(69793480704,coef2875),(137438953536,coef2876)])]
def raw330 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.mul (.x 0) jet13) (.mul (.x 8) jet20))) (.scale w13 (.add (.mul (.x 2) jet10) (.mul (.x 2) jet10)))) (.scale w5 (.add (.mul (.x 2) jet11) (.mul (.x 4) jet10)))) (.scale w14 (.add (.mul (.x 2) jet12) (.mul (.x 6) jet10)))) (.scale w15 (.add (.mul (.x 4) jet11) (.mul (.x 4) jet11)))) (.scale w1 (.add (.mul (.x 5) jet8) (.mul (.x 5) jet8)))) (.scale w16 (.add (.mul (.x 6) jet12) (.mul (.x 6) jet12)))) (.zero)))
def data330 : Step.Table :=
  [(0,[]),
   (1,[(64,coef141)]),
   (2,[(2,coef2877),(128,coef2878),(4097,coef2879),(8192,coef2880),(262208,coef1968),
     (524288,w46),(16777217,coef2881),(16781312,coef2882),(33554432,coef2883),(1073741825,coef2884),
     (1073745920,coef2885),(1090519040,coef2886),(2147483648,coef2887),(68719476737,coef48),(68719480832,coef113),
     (68736253952,coef7)]),
   (3,[(192,coef2888),(4161,coef2889),(8256,coef2890),(262146,coef400),(262272,coef2891),
     (266241,coef402),(270336,coef403),(524352,coef2892),(786432,coef291),(16777281,coef2889),
     (16781376,coef142),(17039361,coef405),(17043456,coef406),(33554496,coef2893),(33816576,coef2894),
     (1073741889,coef2895),(1073745984,coef2896),(1074003969,coef2897),(1074008064,coef2898),(1090519104,coef2899),
     (1090781184,coef2900),(2147483712,coef2901),(2147745792,coef2902),(68719476801,coef356),(68719480896,coef2903),
     (68719738881,coef1244),(68719742976,coef48),(68736254016,coef126),(68736516096,coef397),(69793218624,coef2904),
     (69793480704,coef2905)])]
def raw331 : Step := (.save (.add (.add (.add (.mul (.x 0) raw330) (.mul jet8 jet20)) (.add (.mul (.x 1) jet170) (.mul jet1 jet9))) (.add (.mul (.x 2) jet98) (.mul jet39 jet10))))
def raw332 : Step := (.save (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet111) (.mul jet13 jet9)) (.add (.mul (.x 8) raw319) (.mul jet9 jet13)))) (.scale w2 (.add (.add (.mul (.x 2) jet225) (.mul jet22 jet10)) (.add (.mul (.x 3) jet226) (.mul jet10 jet22))))) (.scale w3 (.add (.add (.mul (.x 3) raw318) (.mul jet12 jet22)) (.add (.mul (.x 6) jet225) (.mul jet22 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet111) (.mul jet13 jet8)) (.add (.mul (.x 8) raw330) (.mul jet8 jet13))))) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet112) (.mul jet7 jet20)) (.add (.mul (.x 8) jet153) (.mul jet2 jet13)))) (.scale w13 (.add (.add (.mul (.x 2) jet179) (.mul jet4 jet10)) (.add (.mul (.x 2) jet179) (.mul jet4 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet154) (.mul jet28 jet10)) (.add (.mul (.x 4) jet179) (.mul jet4 jet11))))) (.scale w14 (.add (.add (.mul (.x 2) jet156) (.mul jet5 jet10)) (.add (.mul (.x 6) jet179) (.mul jet4 jet12))))) (.scale w15 (.add (.add (.mul (.x 4) jet154) (.mul jet28 jet11)) (.add (.mul (.x 4) jet154) (.mul jet28 jet11))))) (.scale w1 (.add (.add (.mul (.x 5) jet170) (.mul jet1 jet8)) (.add (.mul (.x 5) jet170) (.mul jet1 jet8))))) (.scale w16 (.add (.add (.mul (.x 6) jet156) (.mul jet5 jet12)) (.add (.mul (.x 6) jet156) (.mul jet5 jet12))))))) (.scale negOne raw331)))
def raw333 : Step := (.save (.scale w53 raw332))
def data333 : Step.Table :=
  [(0,[]),
   (1,[(64,coef159)]),
   (2,[(128,coef481),(4097,coef514),(8192,coef2906),(16777217,coef514),(16781312,coef2907),
     (33554432,coef1554),(1073741825,coef2908),(1073745920,coef1543),(1090519040,coef179),(2147483648,coef2908)]),
   (3,[(66,coef2909),(192,coef2910),(4161,coef2911),(8256,coef2912),(262272,coef2913),
     (266241,coef1825),(270336,coef2361),(524352,w46),(16777281,coef2914),(16781376,coef2915),
     (17039361,coef1825),(17043456,coef2916),(33554496,coef2917),(33816576,coef2918),(1073741889,coef2919),
     (1073745984,coef2920),(1074003969,coef2921),(1074008064,coef2922),(1090519104,coef2923),(1090781184,coef856),
     (2147483712,coef2924),(2147745792,coef2925),(68719476801,coef2926),(68719480896,coef2927),(68719738881,coef2928),
     (68719742976,coef2929),(68736254016,coef2930),(68736516096,coef811),(69793218624,coef2931),(69793480704,coef863),
     (137438953536,coef2932)])]
def raw334 : Step := (.wrap (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 1) jet111) (.mul jet13 jet9)) (.add (.mul (.x 8) raw319) (.mul jet9 jet13)))) (.scale w2 (.add (.add (.mul (.x 2) jet225) (.mul jet22 jet10)) (.add (.mul (.x 3) jet226) (.mul jet10 jet22))))) (.scale w3 (.add (.add (.mul (.x 3) raw318) (.mul jet12 jet22)) (.add (.mul (.x 6) jet225) (.mul jet22 jet12))))) (.scale w1 (.add (.add (.mul (.x 5) jet111) (.mul jet13 jet8)) (.add (.mul (.x 8) raw330) (.mul jet8 jet13))))) (.scale w44 raw333)))
def data334 : Step.Table :=
  [(0,[]),
   (1,[(64,coef322)]),
   (2,[(2,coef892),(128,coef2933),(4097,coef2934),(8192,coef2935),(262208,coef1573),
     (524288,coef7),(16777217,coef2936),(16781312,coef2937),(33554432,coef2938),(1073741825,coef2939),
     (1073745920,coef2940),(1090519040,coef2941),(2147483648,coef2942),(68719476737,coef2943),(68719480832,w1),
     (68736253952,w24)]),
   (3,[(66,coef2944),(192,coef2945),(4161,coef2946),(8256,coef2947),(262146,coef100),
     (262272,coef2948),(266241,coef2949),(270336,coef2950),(524352,coef2951),(16777281,coef2952),
     (16781376,coef2953),(17039361,coef2954),(17043456,coef2955),(33554496,coef2956),(33816576,coef2957),
     (1073741889,coef2958),(1073745984,coef2959),(1074003969,coef2960),(1074008064,coef2961),(1090519104,coef2962),
     (1090781184,coef2963),(2147483712,coef2964),(2147745792,coef2965),(68719476801,coef2966),(68719480896,coef2967),
     (68719738881,coef369),(68719742976,coef1563),(68736254016,coef2968),(68736516096,coef2969),(69793218624,coef2970),
     (69793480704,coef2971),(137438953536,coef48)])]
def raw335 : Step := (.save (.add (.add (.add (.mul (.x 0) raw319) (.mul jet9 jet20)) (.add (.mul (.x 1) jet155) (.mul jet19 jet9))) (.add (.mul (.x 2) jet102) (.mul jet38 jet10))))
def raw336 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 1) jet155) (.mul jet19 jet9)) (.add (.mul (.x 1) jet155) (.mul jet19 jet9)))) (.scale w4 (.add (.add (.mul (.x 2) jet179) (.mul jet4 jet10)) (.add (.mul (.x 2) jet179) (.mul jet4 jet10))))) (.scale w5 (.add (.add (.mul (.x 2) jet154) (.mul jet28 jet10)) (.add (.mul (.x 4) jet179) (.mul jet4 jet11))))) (.scale w6 (.add (.add (.mul (.x 3) jet184) (.mul jet3 jet22)) (.add (.mul (.x 7) jet152) (.mul jet6 jet21))))) (.scale w7 (.add (.add (.mul (.x 4) jet154) (.mul jet28 jet11)) (.add (.mul (.x 4) jet154) (.mul jet28 jet11))))) (.scale w8 (.add (.add (.mul (.x 4) jet156) (.mul jet5 jet11)) (.add (.mul (.x 6) jet154) (.mul jet28 jet12))))) (.scale w9 (.add (.add (.mul (.x 6) jet156) (.mul jet5 jet12)) (.add (.mul (.x 6) jet156) (.mul jet5 jet12))))))) (.scale negOne raw335)))
def raw337 : Step := (.save (.scale w47 raw336))
def data337 : Step.Table :=
  [(0,[(0,coef249)]),
   (1,[(262144,coef2972)]),
   (2,[(2,coef2973),(128,coef220),(4097,coef2974),(8192,coef2975),(262208,coef62),
     (524288,coef7),(16777217,coef2976),(16781312,coef2977),(33554432,coef2978),(1073741825,coef2406),
     (1073745920,coef1189),(1090519040,coef189),(2147483648,coef2979),(68719476737,coef1420),(68719480832,coef898),
     (68736253952,coef2980),(69793218560,coef1420),(137438953472,coef1204)]),
   (3,[(66,coef2981),(4161,coef2982),(8256,coef2983),(262146,coef2984),(262272,coef20),
     (266241,coef2985),(270336,coef2986),(524352,coef21),(16777281,coef2987),(16781376,coef2988),
     (17039361,coef2989),(17043456,coef2990),(33554496,coef2991),(33816576,coef2367),(1073741889,coef2992),
     (1073745984,coef2993),(1074003969,coef2994),(1074008064,coef2995),(1090519104,coef2996),(1090781184,coef2997),
     (2147483712,coef2998),(2147745792,coef2999),(68719476801,coef3000),(68719480896,coef3001),(68719738881,coef583),
     (68719742976,coef64),(68736254016,coef3002),(68736516096,coef834),(69793218624,coef3003),(69793480704,coef2371),
     (137438953536,coef3004),(137439215616,coef44)])]
def raw338 : Step := (.wrap (.add (.zero) (.scale w1 raw337)))
def data338 : Step.Table :=
  [(0,[(0,coef249)]),
   (1,[(262144,coef2972)]),
   (2,[(2,coef2973),(128,coef220),(4097,coef2974),(8192,coef2975),(262208,coef62),
     (524288,coef7),(16777217,coef2976),(16781312,coef2977),(33554432,coef2978),(1073741825,coef2406),
     (1073745920,coef1189),(1090519040,coef189),(2147483648,coef2979),(68719476737,coef1420),(68719480832,coef898),
     (68736253952,coef2980),(69793218560,coef1420),(137438953472,coef1204)]),
   (3,[(66,coef2981),(4161,coef2982),(8256,coef2983),(262146,coef2984),(262272,coef20),
     (266241,coef2985),(270336,coef2986),(524352,coef21),(16777281,coef2987),(16781376,coef2988),
     (17039361,coef2989),(17043456,coef2990),(33554496,coef2991),(33816576,coef2367),(1073741889,coef2992),
     (1073745984,coef2993),(1074003969,coef2994),(1074008064,coef2995),(1090519104,coef2996),(1090781184,coef2997),
     (2147483712,coef2998),(2147745792,coef2999),(68719476801,coef3000),(68719480896,coef3001),(68719738881,coef583),
     (68719742976,coef64),(68736254016,coef3002),(68736516096,coef834),(69793218624,coef3003),(69793480704,coef2371),
     (137438953536,coef3004),(137439215616,coef44)])]
def raw339 : Step := (.save (.add (.add (.add (.mul (.x 0) jet226) (.mul jet10 jet20)) (.add (.mul (.x 1) jet179) (.mul jet4 jet9))) (.add (.mul (.x 2) jet103) (.mul jet44 jet10))))
def raw340 : Step := (.save (.add (.add (.add (.add (.add (.scale w22 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w22 (.add (.add (.mul (.x 1) jet193) (.mul jet21 jet9)) (.add (.mul (.x 7) raw319) (.mul jet9 jet21))))) (.scale w0 (.add (.add (.mul (.x 2) jet111) (.mul jet13 jet10)) (.add (.mul (.x 8) jet226) (.mul jet10 jet13))))) (.scale w23 (.add (.add (.mul (.x 5) jet193) (.mul jet21 jet8)) (.add (.mul (.x 7) raw330) (.mul jet8 jet21))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet152) (.mul jet6 jet20)) (.add (.mul (.x 3) jet153) (.mul jet2 jet22)))) (.scale w10 (.add (.add (.mul (.x 1) jet156) (.mul jet5 jet9)) (.add (.mul (.x 6) jet155) (.mul jet19 jet12))))) (.scale w0 (.add (.add (.mul (.x 2) jet170) (.mul jet1 jet10)) (.add (.mul (.x 5) jet179) (.mul jet4 jet8))))) (.scale w10 (.add (.add (.mul (.x 3) jet112) (.mul jet7 jet22)) (.add (.mul (.x 8) jet152) (.mul jet6 jet13))))))) (.scale negOne raw339)))
def raw341 : Step := (.save (.add (.scale w51 raw340) (.scale w52 jet158)))
def data341 : Step.Table :=
  [(0,[]),
   (1,[(1,coef233),(4096,coef55),(16777216,coef65),(1073741824,coef233)]),
   (2,[(65,coef21),(4160,coef3005),(262145,coef326),(266240,coef3006),(16777280,coef3007),
     (17039360,coef3008),(1073741888,coef228),(1074003968,coef927),(68719476800,coef3009)])]
def raw342 : Step := (.wrap (.add (.add (.add (.add (.scale w22 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w22 (.add (.add (.mul (.x 1) jet193) (.mul jet21 jet9)) (.add (.mul (.x 7) raw319) (.mul jet9 jet21))))) (.scale w0 (.add (.add (.mul (.x 2) jet111) (.mul jet13 jet10)) (.add (.mul (.x 8) jet226) (.mul jet10 jet13))))) (.scale w23 (.add (.add (.mul (.x 5) jet193) (.mul jet21 jet8)) (.add (.mul (.x 7) raw330) (.mul jet8 jet21))))) (.scale w48 raw341)))
def data342 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3010),(16777216,coef3010)]),
   (2,[(4160,coef3011),(16777280,coef2012),(1074003968,coef2342),(68719476800,coef321)])]
def raw343 : Step := (.wrap (.add (.add (.scale w24 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w0 (.add (.add (.mul (.x 4) jet111) (.mul jet13 jet11)) (.add (.mul (.x 8) jet147) (.mul jet11 jet13))))) (.zero)))
def data343 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3012),(16777216,coef3012)]),
   (2,[(4160,coef3013),(266240,coef69),(16777280,coef1363),(17039360,coef69),(1074003968,coef878),
     (68719476800,w46)])]
def raw344 : Step := (.wrap (.add (.add (.add (.add (.scale w25 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w24 (.add (.add (.mul (.x 0) raw318) (.mul jet12 jet20)) (.add (.mul (.x 6) jet151) (.mul jet20 jet12))))) (.scale w25 (.add (.add (.mul (.x 1) jet193) (.mul jet21 jet9)) (.add (.mul (.x 7) raw319) (.mul jet9 jet21))))) (.scale w26 (.add (.add (.mul (.x 5) jet193) (.mul jet21 jet8)) (.add (.mul (.x 7) raw330) (.mul jet8 jet21))))) (.scale w49 raw341)))
def data344 : Step.Table :=
  [(0,[]),
   (1,[(4096,coef3014),(16777216,coef3014),(1073741824,coef1440)]),
   (2,[(4160,coef3015),(16777280,coef3016),(1073741888,coef3017),(1074003968,coef395),(68719476800,coef1193)])]
def raw345 : Step := (.save (.add (.add (.add (.mul (.x 0) jet225) (.mul jet22 jet20)) (.add (.mul (.x 1) jet152) (.mul jet6 jet9))) (.add (.mul (.x 2) jet227) (.mul jet41 jet10))))
def raw346 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet193) (.mul jet21 jet20)) (.add (.mul (.x 7) jet151) (.mul jet20 jet21)))) (.scale w1 (.add (.add (.mul (.x 1) raw318) (.mul jet12 jet9)) (.add (.mul (.x 6) raw319) (.mul jet9 jet12))))) (.scale w1 (.add (.add (.mul (.x 3) jet111) (.mul jet13 jet22)) (.add (.mul (.x 8) jet225) (.mul jet22 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) raw318) (.mul jet12 jet8)) (.add (.mul (.x 6) raw330) (.mul jet8 jet12))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet154) (.mul jet28 jet20)) (.add (.mul (.x 4) jet153) (.mul jet2 jet11)))) (.scale w1 (.add (.add (.mul (.x 1) jet152) (.mul jet6 jet9)) (.add (.mul (.x 3) jet155) (.mul jet19 jet22))))) (.scale w0 (.add (.add (.mul (.x 3) jet170) (.mul jet1 jet22)) (.add (.mul (.x 5) jet152) (.mul jet6 jet8))))))) (.scale negOne raw345)))
def data346 : Step.Table :=
  [(0,[]),
   (1,[(1,w24),(4096,coef3018),(16777216,coef249),(1073741824,coef563)]),
   (2,[(65,coef3019),(4160,coef3020),(262145,coef866),(266240,coef159),(16777280,coef3021),
     (17039360,coef303),(1073741888,coef2222),(1074003968,coef36),(68719476800,coef3022)])]
def raw347 : Step := (.save (.add (.add (.add (.mul (.x 3) jet61) (.mul jet8 jet6)) (.add (.mul (.x 4) jet128) (.mul jet1 jet28))) (.add (.mul (.x 5) jet57) (.mul jet39 jet1))))
def raw348 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.add (.mul (.x 0) jet67) (.mul jet14 jet2)) (.add (.mul (.x 8) jet54) (.mul jet23 jet7)))) (.scale w13 (.add (.add (.mul (.x 2) jet81) (.mul jet44 jet4)) (.add (.mul (.x 2) jet81) (.mul jet44 jet4))))) (.scale w5 (.add (.add (.mul (.x 2) jet53) (.mul jet29 jet4)) (.add (.mul (.x 4) jet81) (.mul jet44 jet28))))) (.scale w14 (.add (.add (.mul (.x 2) jet80) (.mul jet40 jet4)) (.add (.mul (.x 6) jet81) (.mul jet44 jet5))))) (.scale w15 (.add (.add (.mul (.x 4) jet53) (.mul jet29 jet28)) (.add (.mul (.x 4) jet53) (.mul jet29 jet28))))) (.scale w1 (.add (.add (.mul (.x 5) jet57) (.mul jet39 jet1)) (.add (.mul (.x 5) jet57) (.mul jet39 jet1))))) (.scale w16 (.add (.add (.mul (.x 6) jet80) (.mul jet40 jet5)) (.add (.mul (.x 6) jet80) (.mul jet40 jet5))))))) (.scale negOne raw347)))
def data348 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef62),(4160,coef3023),(262145,coef181),(266240,coef303),(16777280,coef3024),
     (1073741888,coef62),(68719476800,coef653)])]
def raw349 : Step := (.save (.add (.add (.mul (.x 0) jet97) (.mul (.x 1) jet50)) (.mul (.x 2) jet78)))
def raw350 : Step := (.save (.add (.add (.add (.add (.scale w58 (.wrap raw346)) (.scale w58 (.wrap raw321))) (.scale w58 (.wrap raw348))) (.scale w59 (.wrap raw325))) (.scale w59 raw349)))
def data350 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef69),(4160,coef3025),(262145,coef2217),(266240,coef1566),(16777280,coef3026),
     (1073741888,coef3027),(68719476800,coef2220)])]
def raw351 : Step := (.save (.add (.add (.scale w47 raw323) (.scale w1 raw327)) (.scale w44 raw350)))
def data351 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1452),(4096,coef1304),(16777216,coef60),(1073741824,coef55)]),
   (2,[(65,coef140),(4160,coef3028),(262145,coef377),(266240,coef1289),(16777280,coef216),
     (17039360,coef3029),(1073741888,coef3030),(1074003968,coef515),(68719476800,coef3031)])]
def raw352 : Step := (.save (.add (.scale w47 raw325) (.scale w44 raw350)))
def data352 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef3032),(4160,coef3033),(262145,coef363),(266240,coef2246),(16777280,coef3034),
     (1073741888,coef53),(68719476800,coef1688)])]
def raw353 : Step := (.save (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet193) (.mul jet21 jet20)) (.add (.mul (.x 7) jet151) (.mul jet20 jet21)))) (.scale w2 (.add (.add (.mul (.x 1) raw318) (.mul jet12 jet9)) (.add (.mul (.x 6) raw319) (.mul jet9 jet12))))) (.scale w0 (.add (.add (.mul (.x 7) jet111) (.mul jet13 jet21)) (.add (.mul (.x 8) jet193) (.mul jet21 jet13))))) (.add (.scale w47 raw351) (.scale w1 raw352))))
def data353 : Step.Table :=
  [(0,[]),
   (1,[(1,coef303),(4096,coef315),(16777216,coef955),(1073741824,coef303)]),
   (2,[(65,coef3035),(4160,coef3036),(262145,coef1707),(266240,coef1723),(16777280,coef3037),
     (17039360,coef3038),(1073741888,coef3039),(1074003968,coef3040),(68719476800,coef3041)])]
def raw354 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) raw330) (.mul jet8 jet9)) (.add (.mul (.x 5) raw319) (.mul jet9 jet8)))) (.scale w40 (.add (.add (.mul (.x 2) jet226) (.mul jet10 jet10)) (.add (.mul (.x 2) jet226) (.mul jet10 jet10))))) (.scale w41 (.add (.add (.mul (.x 2) jet147) (.mul jet11 jet10)) (.add (.mul (.x 4) jet226) (.mul jet10 jet11))))) (.scale w42 (.add (.add (.mul (.x 4) jet147) (.mul jet11 jet11)) (.add (.mul (.x 4) jet147) (.mul jet11 jet11))))) (.scale w30 (.add (.add (.mul (.x 4) raw318) (.mul jet12 jet11)) (.add (.mul (.x 6) jet147) (.mul jet11 jet12))))) (.scale w43 (.add (.add (.mul (.x 6) raw318) (.mul jet12 jet12)) (.add (.mul (.x 6) raw318) (.mul jet12 jet12))))) (.scale w2 (.add (.add (.mul (.x 7) jet193) (.mul jet21 jet21)) (.add (.mul (.x 7) jet193) (.mul jet21 jet21))))) (.zero)))
def data354 : Step.Table :=
  [(0,[]),
   (1,[(64,coef3042)]),
   (2,[(2,coef310),(128,coef3043),(4097,coef3044),(8192,coef3045),(262208,coef3046),
     (524288,coef321),(16777217,coef3047),(16781312,coef3048),(33554432,coef3049),(1073741825,coef3050),
     (1073745920,coef3051),(1090519040,coef3052),(2147483648,coef3053),(68719476737,coef536),(68719480832,coef1303)]),
   (3,[(66,coef3054),(192,coef3055),(4161,coef3056),(8256,coef3057),(262146,coef296),
     (262272,coef3058),(266241,coef3059),(270336,coef3060),(524352,coef3061),(786432,coef1363),
     (16777281,coef3062),(16781376,coef3063),(17039361,coef3064),(17043456,coef3065),(33554496,coef3066),
     (33816576,coef3067),(1073741889,coef3068),(1073745984,coef3069),(1074003969,coef3070),(1074008064,coef3071),
     (1090519104,coef3072),(1090781184,coef3073),(2147483712,coef3074),(2147745792,coef3075),(68719480896,coef795),
     (68719738881,coef141),(68719742976,w35),(68736254016,coef3076),(68736516096,w33),(69793218624,coef3077),
     (69793480704,coef53),(137438953536,coef719)])]
def raw355 : Step := (.wrap (.add (.zero) (.scale w1 raw351)))
def data355 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1452),(4096,coef1304),(16777216,coef60),(1073741824,coef55)]),
   (2,[(65,coef140),(4160,coef3028),(262145,coef377),(266240,coef1289),(16777280,coef216),
     (17039360,coef3029),(1073741888,coef3030),(1074003968,coef515),(68719476800,coef3031)])]
def raw356 : Step := (.wrap (.add (.zero) (.scale w1 raw333)))
def data356 : Step.Table :=
  [(0,[]),
   (1,[(64,coef159)]),
   (3,[(66,coef2909),(192,coef2910),(4161,coef2911),(8256,coef2912),(262272,coef2913),
     (266241,coef1825),(270336,coef2361),(524352,w46),(16777281,coef2914),(16781376,coef2915),
     (17039361,coef1825),(17043456,coef2916),(33554496,coef2917),(33816576,coef2918),(1073741889,coef2919),
     (1073745984,coef2920),(1074003969,coef2921),(1074008064,coef2922),(1090519104,coef2923),(1090781184,coef856),
     (2147483712,coef2924),(2147745792,coef2925),(68719476801,coef2926),(68719480896,coef2927),(68719738881,coef2928),
     (68719742976,coef2929),(68736254016,coef2930),(68736516096,coef811),(69793218624,coef2931),(69793480704,coef863),
     (137438953536,coef2932)])]
def raw357 : Step := (.wrap (.add (.zero) (.scale w1 raw341)))
def data357 : Step.Table :=
  [(0,[]),
   (1,[(1,coef233),(4096,coef55),(16777216,coef65),(1073741824,coef233)]),
   (2,[(65,coef21),(4160,coef3005),(262145,coef326),(266240,coef3006),(16777280,coef3007),
     (17039360,coef3008),(1073741888,coef228),(1074003968,coef927),(68719476800,coef3009)])]
def raw358 : Step := (.wrap (.add (.zero) (.scale w1 raw352)))
def data358 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef3032),(4160,coef3033),(262145,coef363),(266240,coef2246),(16777280,coef3034),
     (1073741888,coef53),(68719476800,coef1688)])]
def raw359 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet147) (.mul jet11 jet20)) (.add (.mul (.x 4) jet151) (.mul jet20 jet11)))) (.scale w2 (.add (.add (.mul (.x 1) jet225) (.mul jet22 jet9)) (.add (.mul (.x 3) raw319) (.mul jet9 jet22))))) (.scale w1 (.add (.add (.mul (.x 4) jet111) (.mul jet13 jet11)) (.add (.mul (.x 8) jet147) (.mul jet11 jet13))))) (.scale w1 (.add (.add (.mul (.x 5) jet193) (.mul jet21 jet8)) (.add (.mul (.x 7) raw330) (.mul jet8 jet21))))) (.scale w47 raw341)))
def data359 : Step.Table :=
  [(0,[]),
   (1,[(1,coef845),(4096,w24),(16777216,coef177),(1073741824,coef845)]),
   (2,[(65,coef3078),(4160,coef3079),(262145,coef33),(266240,coef3080),(16777280,coef3081),
     (17039360,coef3082),(1073741888,coef3083),(1074003968,coef3084),(68719476800,coef3085)])]
def raw360 : Step := (.wrap (.add (.add (.add (.add (.mul (.x 6) raw359) (.mul jet193 jet12)) (.add (.mul jet21 raw318) (.mul jet12 jet193))) (.add (.add (.mul (.x 7) raw353) (.mul jet184 jet21)) (.add (.mul jet3 jet193) (.mul jet21 jet184)))) (.add (.add (.mul (.x 8) raw354) (.mul jet186 jet13)) (.add (.mul jet35 jet111) (.mul jet13 jet186)))))
def data360 : Step.Table :=
  [(3,[(66,coef3086),(192,coef3087),(4161,coef3088),(8256,coef3089),(262146,coef3090),
     (262272,coef3091),(266241,coef181),(270336,coef3092),(524352,coef3093),(16777281,coef3094),
     (16781376,coef3095),(17039361,coef3096),(17043456,coef3097),(33554496,coef3098),(33816576,coef3099),
     (1073741889,coef3100),(1073745984,coef3101),(1074003969,coef3102),(1074008064,coef34),(1090519104,coef3103),
     (1090781184,coef3104),(2147483712,coef3105),(2147745792,coef3106),(68719476801,coef3107),(68719480896,coef3108),
     (68736254016,coef3109),(69793218624,coef3110),(137438953536,coef50)])]

theorem batch06 :
    (((((raw309.verify data309 &&
    raw310.verify data310) &&
    (raw311.verify data311 &&
    raw312.verify data312)) &&
    ((raw313.verify data313 &&
    raw314.verify data314) &&
    (raw316.verify data316 &&
    (raw318.verify data318 &&
    raw319.verify data319)))) &&
    (((raw321.verify data321 &&
    raw323.verify data323) &&
    (raw325.verify data325 &&
    raw327.verify data327)) &&
    ((raw329.verify data329 &&
    raw330.verify data330) &&
    (raw333.verify data333 &&
    (raw334.verify data334 &&
    raw337.verify data337))))) &&
    ((((raw338.verify data338 &&
    raw341.verify data341) &&
    (raw342.verify data342 &&
    raw343.verify data343)) &&
    ((raw344.verify data344 &&
    raw346.verify data346) &&
    (raw348.verify data348 &&
    (raw350.verify data350 &&
    raw351.verify data351)))) &&
    (((raw352.verify data352 &&
    raw353.verify data353) &&
    (raw354.verify data354 &&
    raw355.verify data355)) &&
    ((raw356.verify data356 &&
    raw357.verify data357) &&
    (raw358.verify data358 &&
    (raw359.verify data359 &&
    raw360.verify data360)))))) = true := by
  decide +kernel

def jet309 : Step := raw309.supply data309 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch06)))))
def jet310 : Step := raw310.supply data310 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch06)))))
def jet311 : Step := raw311.supply data311 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch06)))))
def jet312 : Step := raw312.supply data312 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch06)))))
def jet313 : Step := raw313.supply data313 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch06)))))
def jet314 : Step := raw314.supply data314 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch06)))))
def jet316 : Step := raw316.supply data316 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch06)))))
def jet318 : Step := raw318.supply data318 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch06))))))
def jet319 : Step := raw319.supply data319 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch06))))))
def jet321 : Step := raw321.supply data321 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch06)))))
def jet323 : Step := raw323.supply data323 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch06)))))
def jet325 : Step := raw325.supply data325 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch06)))))
def jet327 : Step := raw327.supply data327 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch06)))))
def jet329 : Step := raw329.supply data329 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch06)))))
def jet330 : Step := raw330.supply data330 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch06)))))
def jet333 : Step := raw333.supply data333 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch06)))))
def jet334 : Step := raw334.supply data334 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch06))))))
def jet337 : Step := raw337.supply data337 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch06))))))
def jet338 : Step := raw338.supply data338 (Step.lhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch06)))))
def jet341 : Step := raw341.supply data341 (Step.rhs (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch06)))))
def jet342 : Step := raw342.supply data342 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch06)))))
def jet343 : Step := raw343.supply data343 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch06)))))
def jet344 : Step := raw344.supply data344 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch06)))))
def jet346 : Step := raw346.supply data346 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch06)))))
def jet348 : Step := raw348.supply data348 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch06)))))
def jet350 : Step := raw350.supply data350 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch06))))))
def jet351 : Step := raw351.supply data351 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch06))))))
def jet352 : Step := raw352.supply data352 (Step.lhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch06)))))
def jet353 : Step := raw353.supply data353 (Step.rhs (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch06)))))
def jet354 : Step := raw354.supply data354 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch06)))))
def jet355 : Step := raw355.supply data355 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch06)))))
def jet356 : Step := raw356.supply data356 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch06)))))
def jet357 : Step := raw357.supply data357 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch06)))))
def jet358 : Step := raw358.supply data358 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch06)))))
def jet359 : Step := raw359.supply data359 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch06))))))
def jet360 : Step := raw360.supply data360 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch06))))))

end
end Ericksen.AppendixJ.Contact
