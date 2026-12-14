import AppendixJ.ClaspProofNodes04

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def raw258 : Step := (.save (.add (.add (.add (.mul (.x 0) jet213) (.mul jet11 jet23)) (.add (.mul (.x 1) jet236) (.mul jet28 jet38))) (.add (.mul (.x 2) jet257) (.mul jet29 jet44))))
def raw259 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.mul (.x 0) jet213) (.mul jet11 jet23)) (.add (.mul (.x 4) jet206) (.mul jet20 jet29)))) (.scale w0 (.add (.add (.mul (.x 4) jet138) (.mul jet13 jet29)) (.add (.mul (.x 8) jet213) (.mul jet11 jet14))))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.add (.mul (.x 0) jet238) (.mul jet6 jet23)) (.add (.mul (.x 3) jet208) (.mul jet2 jet41)))) (.scale w0 (.add (.add (.mul (.x 1) jet236) (.mul jet28 jet38)) (.add (.mul (.x 4) jet234) (.mul jet19 jet29))))) (.scale w11 (.add (.add (.mul (.x 1) jet239) (.mul jet5 jet38)) (.add (.mul (.x 6) jet234) (.mul jet19 jet40))))) (.scale w11 (.add (.add (.mul (.x 3) jet140) (.mul jet7 jet41)) (.add (.mul (.x 8) jet238) (.mul jet6 jet14))))))) (.scale negOne raw258)))
def raw260 : Step := (.save (.add (.scale w51 jet256) (.scale w52 raw259)))
def data260 : Step.Table :=
  [(0,[]),
   (1,[(64,coef2370)]),
   (2,[(2,coef2371),(128,coef2372),(4097,coef2373),(8192,coef2374),(262208,coef2375),
     (524288,coef347),(16777217,coef2376),(16781312,coef2377),(33554432,coef2378),(1073741825,coef2379),
     (1073745920,coef2380),(1090519040,coef2381),(2147483648,coef2382),(68719476737,w44),(68719480832,coef1490),
     (68736253952,coef324),(69793218560,coef934),(137438953472,coef85)]),
   (3,[(66,coef2383),(192,coef2384),(4161,coef2385),(8256,coef2386),(262146,coef1053),
     (262272,coef2387),(266241,coef2388),(270336,coef2389),(524352,coef2390),(16777281,coef2391),
     (16781376,coef2392),(17039361,coef2393),(17043456,coef7),(33554496,coef2394),(33816576,coef2395),
     (1073741889,coef2396),(1073745984,coef2397),(1074003969,coef2398),(1074008064,coef2399),(1090519104,coef2400),
     (1090781184,coef2401),(2147483712,coef2402),(2147745792,coef2403),(68719476801,coef2404),(68719480896,coef2405),
     (68719738881,coef2406),(68719742976,coef2407),(68736254016,coef2408),(69793218624,coef2409),(137438953536,coef2410)])]
def raw261 : Step := (.save (.add (.add (.add (.add (.scale w25 (.add (.add (.mul (.x 0) jet213) (.mul jet11 jet23)) (.add (.mul (.x 4) jet206) (.mul jet20 jet29)))) (.scale w24 (.add (.add (.mul (.x 0) jet215) (.mul jet12 jet23)) (.add (.mul (.x 6) jet206) (.mul jet20 jet40))))) (.scale w25 (.add (.add (.mul (.x 1) jet249) (.mul jet21 jet38)) (.add (.mul (.x 7) jet214) (.mul jet9 jet35))))) (.scale w26 (.add (.add (.mul (.x 5) jet249) (.mul jet21 jet39)) (.add (.mul (.x 7) jet233) (.mul jet8 jet35))))) (.scale w49 raw260)))
def data261 : Step.Table :=
  [(0,[]),
   (1,[(64,coef249)]),
   (2,[(128,coef322),(4097,coef2411),(8192,coef2412),(262208,w0),(16777217,coef2411),
     (16781312,coef2413),(33554432,coef2414),(1073741825,coef1286),(1073745920,coef2415),(1090519040,coef1299),
     (2147483648,coef381)])]
def raw262 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet233) (.mul jet8 jet38)) (.add (.mul (.x 5) jet214) (.mul jet9 jet39)))) (.scale w28 (.add (.add (.mul (.x 2) jet243) (.mul jet10 jet44)) (.add (.mul (.x 2) jet243) (.mul jet10 jet44))))) (.scale w29 (.add (.add (.mul (.x 2) jet213) (.mul jet11 jet44)) (.add (.mul (.x 4) jet243) (.mul jet10 jet29))))) (.scale w30 (.add (.add (.mul (.x 2) jet215) (.mul jet12 jet44)) (.add (.mul (.x 6) jet243) (.mul jet10 jet40))))) (.scale w31 (.add (.add (.mul (.x 4) jet213) (.mul jet11 jet29)) (.add (.mul (.x 4) jet213) (.mul jet11 jet29))))) (.scale w32 (.add (.add (.mul (.x 6) jet215) (.mul jet12 jet40)) (.add (.mul (.x 6) jet215) (.mul jet12 jet40))))) (.scale w1 (.add (.add (.mul (.x 8) jet138) (.mul jet13 jet14)) (.add (.mul (.x 8) jet138) (.mul jet13 jet14))))) (.zero)))
def data262 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,w35),(4160,coef2416),(262145,coef217),(266240,coef163),(16777280,coef2417),
     (1073741888,coef2418),(68719476800,coef775)])]
def raw263 : Step := (.save (.add (.add (.scale w38 (.add (.add (.mul (.x 3) jet215) (.mul jet12 jet41)) (.add (.mul (.x 6) jet212) (.mul jet22 jet40)))) (.scale w24 (.add (.add (.mul (.x 4) jet249) (.mul jet21 jet29)) (.add (.mul (.x 7) jet213) (.mul jet11 jet35))))) (.scale w50 jet247)))
def data263 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef291),(4160,coef2419),(262145,coef2420),(266240,coef2421),(16777280,coef2422),
     (1073741888,coef366),(68719476800,coef2423)])]
def raw264 : Step := (.save (.add (.add (.add (.add (.mul (.x 0) jet232) (.mul jet147 jet23)) (.add (.mul jet11 jet206) (.mul jet20 jet213))) (.add (.add (.mul (.x 1) jet253) (.mul jet154 jet38)) (.add (.mul jet28 jet214) (.mul jet9 jet236)))) (.add (.add (.mul (.x 2) raw263) (.mul jet107 jet44)) (.add (.mul jet29 jet243) (.mul jet10 jet257)))))
def raw265 : Step := (.wrap (.add (.add (.add (.scale w24 (.add (.add (.add (.mul (.x 0) jet232) (.mul jet147 jet23)) (.add (.mul jet11 jet206) (.mul jet20 jet213))) (.add (.add (.mul (.x 4) jet248) (.mul jet151 jet29)) (.add (.mul jet20 jet213) (.mul jet11 jet206))))) (.scale w0 (.add (.add (.add (.mul (.x 4) jet250) (.mul jet111 jet29)) (.add (.mul jet13 jet213) (.mul jet11 jet138))) (.add (.add (.mul (.x 8) jet232) (.mul jet147 jet14)) (.add (.mul jet11 jet138) (.mul jet13 jet213)))))) (.scale negOne (.add (.add (.add (.scale w11 (.add (.add (.add (.mul (.x 0) jet251) (.mul jet152 jet23)) (.add (.mul jet6 jet206) (.mul jet20 jet238))) (.add (.add (.mul (.x 3) jet252) (.mul jet153 jet41)) (.add (.mul jet2 jet212) (.mul jet22 jet208))))) (.scale w0 (.add (.add (.add (.mul (.x 1) jet253) (.mul jet154 jet38)) (.add (.mul jet28 jet214) (.mul jet9 jet236))) (.add (.add (.mul (.x 4) jet254) (.mul jet155 jet29)) (.add (.mul jet19 jet213) (.mul jet11 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 1) raw261) (.mul jet156 jet38)) (.add (.mul jet5 jet214) (.mul jet9 jet239))) (.add (.add (.mul (.x 6) jet254) (.mul jet155 jet40)) (.add (.mul jet19 jet215) (.mul jet12 jet234)))))) (.scale w11 (.add (.add (.add (.mul (.x 3) raw262) (.mul jet112 jet41)) (.add (.mul jet7 jet212) (.mul jet22 jet140))) (.add (.add (.mul (.x 8) jet251) (.mul jet152 jet14)) (.add (.mul jet6 jet138) (.mul jet13 jet238)))))))) (.scale negOne raw264)))
def data265 : Step.Table :=
  [(3,[(66,coef2424),(192,coef2425),(4161,coef2426),(8256,coef2427),(262146,coef2428),
     (262272,coef2429),(266241,coef2430),(270336,coef2431),(524352,coef2432),(786432,coef2007),
     (16777281,coef2433),(16781376,coef2434),(17039361,coef2435),(17043456,coef2436),(33554496,coef2437),
     (33816576,coef2438),(1073741889,coef2439),(1073745984,coef2440),(1074003969,coef2441),(1074008064,coef2442),
     (1090519104,coef2443),(1090781184,coef2444),(2147483712,coef2445),(2147745792,coef2446),(68719476801,coef2447),
     (68719480896,coef2448),(68719738881,coef2449),(68719742976,coef2450),(68736254016,coef2451),(68736516096,coef2452),
     (69793218624,coef2453),(69793480704,coef2454),(137438953536,coef2455),(137439215616,coef113)])]
def raw266 : Step := (.save (.add (.add (.add (.mul (.x 0) jet249) (.mul jet21 jet23)) (.add (.mul (.x 1) jet237) (.mul jet3 jet38))) (.add (.mul (.x 2) jet92) (.mul jet35 jet44))))
def raw267 : Step := (.save (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet249) (.mul jet21 jet23)) (.add (.mul (.x 7) jet206) (.mul jet20 jet35)))) (.scale w2 (.add (.add (.mul (.x 1) jet215) (.mul jet12 jet38)) (.add (.mul (.x 6) jet214) (.mul jet9 jet40))))) (.scale w0 (.add (.add (.mul (.x 7) jet138) (.mul jet13 jet35)) (.add (.mul (.x 8) jet249) (.mul jet21 jet14))))) (.scale negOne (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet236) (.mul jet28 jet23)) (.add (.mul (.x 4) jet208) (.mul jet2 jet29)))) (.scale w2 (.add (.add (.mul (.x 1) jet238) (.mul jet6 jet38)) (.add (.mul (.x 3) jet234) (.mul jet19 jet41))))) (.scale w1 (.add (.add (.mul (.x 4) jet140) (.mul jet7 jet29)) (.add (.mul (.x 8) jet236) (.mul jet28 jet14))))) (.scale w1 (.add (.add (.mul (.x 5) jet237) (.mul jet3 jet39)) (.add (.mul (.x 7) jet244) (.mul jet1 jet35))))))) (.scale negOne raw266)))
def raw268 : Step := (.save (.add (.add (.add (.scale w47 raw267) (.scale w47 jet217)) (.scale w1 jet219)) (.scale w1 jet224)))
def data268 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1644)]),
   (2,[(2,coef854),(128,coef2456),(4097,coef2457),(8192,coef2458),(262208,coef1648),
     (524288,coef1124),(16777217,coef2459),(16781312,coef2460),(33554432,coef2461),(1073741825,coef2462),
     (1073745920,coef1653),(1090519040,coef2463),(2147483648,coef2464),(68719476737,coef59),(68719480832,coef1656),
     (68736253952,coef433),(69793218560,coef1657),(137438953472,coef1658)])]
def raw269 : Step := (.save (.add (.zero) (.scale w1 raw268)))
def data269 : Step.Table :=
  [(0,[]),
   (1,[(64,coef1644)]),
   (2,[(2,coef854),(128,coef2456),(4097,coef2457),(8192,coef2458),(262208,coef1648),
     (524288,coef1124),(16777217,coef2459),(16781312,coef2460),(33554432,coef2461),(1073741825,coef2462),
     (1073745920,coef1653),(1090519040,coef2463),(2147483648,coef2464),(68719476737,coef59),(68719480832,coef1656),
     (68736253952,coef433),(69793218560,coef1657),(137438953472,coef1658)])]
def raw270 : Step := (.save (.scale w54 raw259))
def data270 : Step.Table :=
  [(0,[]),
   (1,[(64,coef729)]),
   (2,[(128,coef2465),(4097,coef2466),(8192,coef2467),(262208,coef2468),(524288,coef734),
     (16777217,coef2469),(16781312,coef736),(33554432,coef2470),(1073741825,coef738),(1073745920,coef2471),
     (1090519040,coef2472),(2147483648,coef2473),(68719476737,w39),(68719480832,coef742),(68736253952,coef743),
     (69793218560,coef744),(137438953472,coef745)])]
def raw271 : Step := (.save (.add (.zero) (.scale w1 raw270)))
def data271 : Step.Table :=
  [(0,[]),
   (1,[(64,coef729)]),
   (2,[(128,coef2465),(4097,coef2466),(8192,coef2467),(262208,coef2468),(524288,coef734),
     (16777217,coef2469),(16781312,coef736),(33554432,coef2470),(1073741825,coef738),(1073745920,coef2471),
     (1090519040,coef2472),(2147483648,coef2473),(68719476737,w39),(68719480832,coef742),(68736253952,coef743),
     (69793218560,coef744),(137438953472,coef745)])]
def raw272 : Step := (.save (.add (.add (.add (.mul (.x 0) jet212) (.mul jet22 jet23)) (.add (.mul (.x 1) jet238) (.mul jet6 jet38))) (.add (.mul (.x 2) jet127) (.mul jet41 jet44))))
def raw273 : Step := (.save (.add (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet249) (.mul jet21 jet23)) (.add (.mul (.x 7) jet206) (.mul jet20 jet35)))) (.scale w1 (.add (.add (.mul (.x 1) jet215) (.mul jet12 jet38)) (.add (.mul (.x 6) jet214) (.mul jet9 jet40))))) (.scale w1 (.add (.add (.mul (.x 3) jet138) (.mul jet13 jet41)) (.add (.mul (.x 8) jet212) (.mul jet22 jet14))))) (.scale w1 (.add (.add (.mul (.x 5) jet215) (.mul jet12 jet39)) (.add (.mul (.x 6) jet233) (.mul jet8 jet40))))) (.scale negOne (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet236) (.mul jet28 jet23)) (.add (.mul (.x 4) jet208) (.mul jet2 jet29)))) (.scale w1 (.add (.add (.mul (.x 1) jet238) (.mul jet6 jet38)) (.add (.mul (.x 3) jet234) (.mul jet19 jet41))))) (.scale w0 (.add (.add (.mul (.x 3) jet244) (.mul jet1 jet41)) (.add (.mul (.x 5) jet238) (.mul jet6 jet39))))))) (.scale negOne raw272)))
def raw274 : Step := (.save (.add (.add (.add (.scale w1 raw273) (.scale w1 raw267)) (.scale w47 jet219)) (.scale w44 jet230)))
def data274 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef2474),(4097,coef2475),(8192,coef2476),(262208,coef614),
     (524288,coef615),(16777217,coef2477),(16781312,coef2478),(33554432,coef2479),(1073741825,coef793),
     (1073745920,coef2480),(1090519040,coef2481),(2147483648,coef2482)]),
   (3,[(66,coef2483),(192,coef2484),(4161,coef2485),(8256,coef2486),(262146,coef627),
     (262272,coef2487),(266241,coef2488),(270336,coef2489),(524352,coef2490),(786432,coef632),
     (16777281,coef2491),(16781376,coef2492),(17039361,coef2493),(17043456,coef2494),(33554496,coef2495),
     (33816576,coef2496),(1073741889,coef2497),(1073745984,coef2498),(1074003969,coef2499),(1074008064,coef2500),
     (1090519104,coef2501),(1090781184,coef2502),(2147483712,coef2503),(2147745792,coef2504),(68719476801,coef2505),
     (68719480896,coef2506),(68719738881,coef2507),(68719742976,coef2508),(68736254016,coef2509),(68736516096,coef2510),
     (69793218624,coef2511),(69793480704,coef2512),(137438953536,coef652)])]
def raw275 : Step := (.save (.add (.zero) (.scale w1 raw274)))
def data275 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef2474),(4097,coef2475),(8192,coef2476),(262208,coef614),
     (524288,coef615),(16777217,coef2477),(16781312,coef2478),(33554432,coef2479),(1073741825,coef793),
     (1073745920,coef2480),(1090519040,coef2481),(2147483648,coef2482)])]
def raw276 : Step := (.save (.add (.add (.add (.mul (.x 6) jet138) (.mul jet13 jet40)) (.add (.mul (.x 7) jet140) (.mul jet7 jet35))) (.add (.mul (.x 8) jet136) (.mul jet14 jet14))))
def raw277 : Step := (.save (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet79) (.mul jet39 jet38)) (.add (.mul (.x 5) jet203) (.mul jet38 jet39)))) (.scale w28 (.add (.add (.mul (.x 2) jet94) (.mul jet44 jet44)) (.add (.mul (.x 2) jet94) (.mul jet44 jet44))))) (.scale w29 (.add (.add (.mul (.x 2) jet257) (.mul jet29 jet44)) (.add (.mul (.x 4) jet94) (.mul jet44 jet29))))) (.scale w30 (.add (.add (.mul (.x 2) jet125) (.mul jet40 jet44)) (.add (.mul (.x 6) jet94) (.mul jet44 jet40))))) (.scale w31 (.add (.add (.mul (.x 4) jet257) (.mul jet29 jet29)) (.add (.mul (.x 4) jet257) (.mul jet29 jet29))))) (.scale w32 (.add (.add (.mul (.x 6) jet125) (.mul jet40 jet40)) (.add (.mul (.x 6) jet125) (.mul jet40 jet40))))) (.scale w1 (.add (.add (.mul (.x 8) jet136) (.mul jet14 jet14)) (.add (.mul (.x 8) jet136) (.mul jet14 jet14))))))) (.scale negOne raw276)))
def raw278 : Step := (.save (.scale w47 raw277))
def data278 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef563),(128,coef2513),(4097,coef2514),(8192,coef2515),(262208,coef727),
     (16777217,coef2516),(16781312,coef2517),(33554432,coef2518),(1073741825,coef563),(1073745920,coef2519),
     (1090519040,coef1918),(2147483648,coef2520)])]
def raw279 : Step := (.save (.add (.zero) (.scale w1 raw278)))
def data279 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef563),(128,coef2513),(4097,coef2514),(8192,coef2515),(262208,coef727),
     (16777217,coef2516),(16781312,coef2517),(33554432,coef2518),(1073741825,coef563),(1073745920,coef2519),
     (1090519040,coef1918),(2147483648,coef2520)]),
   (3,[(66,coef2521),(192,coef2522),(4161,coef2523),(8256,coef2524),(262146,coef2525),
     (262272,coef2526),(266241,coef2527),(270336,coef2528),(524352,coef2529),(786432,coef1124),
     (16777281,coef2530),(16781376,coef2531),(17039361,coef2532),(17043456,coef2533),(33554496,coef2534),
     (33816576,coef2535),(1073741889,coef2536),(1073745984,coef2537),(1074003969,coef2538),(1074008064,coef2539),
     (1090519104,coef2540),(1090781184,coef2541),(2147483712,coef2542),(2147745792,coef2543),(68719476801,coef2544),
     (68719480896,coef2545),(68719738881,coef355),(68719742976,coef950),(68736254016,coef2546),(68736516096,coef433),
     (69793218624,coef2547),(69793480704,coef71)])]
def raw280 : Step := (.save (.add (.add (.add (.mul (.x 0) jet138) (.mul jet13 jet23)) (.add (.mul (.x 1) jet140) (.mul jet7 jet38))) (.add (.mul (.x 2) jet136) (.mul jet14 jet44))))
def raw281 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet233) (.mul jet8 jet38)) (.add (.mul (.x 5) jet214) (.mul jet9 jet39)))) (.scale w28 (.add (.add (.mul (.x 2) jet243) (.mul jet10 jet44)) (.add (.mul (.x 2) jet243) (.mul jet10 jet44))))) (.scale w29 (.add (.add (.mul (.x 2) jet213) (.mul jet11 jet44)) (.add (.mul (.x 4) jet243) (.mul jet10 jet29))))) (.scale w30 (.add (.add (.mul (.x 2) jet215) (.mul jet12 jet44)) (.add (.mul (.x 6) jet243) (.mul jet10 jet40))))) (.scale w31 (.add (.add (.mul (.x 4) jet213) (.mul jet11 jet29)) (.add (.mul (.x 4) jet213) (.mul jet11 jet29))))) (.scale w32 (.add (.add (.mul (.x 6) jet215) (.mul jet12 jet40)) (.add (.mul (.x 6) jet215) (.mul jet12 jet40))))) (.scale w1 (.add (.add (.mul (.x 8) jet138) (.mul jet13 jet14)) (.add (.mul (.x 8) jet138) (.mul jet13 jet14))))) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet244) (.mul jet1 jet23)) (.add (.mul (.x 5) jet208) (.mul jet2 jet39)))) (.scale w1 (.add (.add (.mul (.x 2) jet237) (.mul jet3 jet44)) (.add (.mul (.x 7) jet235) (.mul jet4 jet35))))) (.scale w3 (.add (.add (.mul (.x 3) jet239) (.mul jet5 jet41)) (.add (.mul (.x 6) jet238) (.mul jet6 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet140) (.mul jet7 jet39)) (.add (.mul (.x 8) jet244) (.mul jet1 jet14))))))) (.scale negOne raw280)))
def raw282 : Step := (.save (.scale w55 raw281))
def data282 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef462),(4160,coef1028),(262145,coef770),(266240,coef1029),(16777280,coef2548),
     (1073741888,coef2549),(68719476800,coef1032)])]
def raw283 : Step := (.save (.add (.zero) (.scale w1 raw282)))
def data283 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef462),(4160,coef1028),(262145,coef770),(266240,coef1029),(16777280,coef2548),
     (1073741888,coef2549),(68719476800,coef1032)])]
def raw284 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.add (.mul (.x 0) jet140) (.mul jet7 jet23)) (.add (.mul (.x 8) jet208) (.mul jet2 jet14)))) (.scale w34 (.add (.add (.mul (.x 2) jet235) (.mul jet4 jet44)) (.add (.mul (.x 2) jet235) (.mul jet4 jet44))))) (.scale w35 (.add (.add (.mul (.x 2) jet239) (.mul jet5 jet44)) (.add (.mul (.x 6) jet235) (.mul jet4 jet40))))) (.scale w2 (.add (.add (.mul (.x 3) jet238) (.mul jet6 jet41)) (.add (.mul (.x 3) jet238) (.mul jet6 jet41))))) (.scale w36 (.add (.add (.mul (.x 4) jet236) (.mul jet28 jet29)) (.add (.mul (.x 4) jet236) (.mul jet28 jet29))))) (.scale w30 (.add (.add (.mul (.x 4) jet239) (.mul jet5 jet29)) (.add (.mul (.x 6) jet236) (.mul jet28 jet40))))) (.scale w37 (.add (.add (.mul (.x 6) jet239) (.mul jet5 jet40)) (.add (.mul (.x 6) jet239) (.mul jet5 jet40))))) (.zero)))
def data284 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef1039),(4160,coef1040),(262145,coef1041),(266240,coef822),(16777280,coef2550),
     (1073741888,coef2551),(68719476800,coef1044)])]
def raw285 : Step := (.save (.add (.add (.add (.mul (.x 0) jet206) (.mul jet20 jet23)) (.add (.mul (.x 1) jet208) (.mul jet2 jet38))) (.add (.mul (.x 2) jet90) (.mul jet23 jet44))))
def raw286 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet206) (.mul jet20 jet23)) (.add (.mul (.x 0) jet206) (.mul jet20 jet23)))) (.scale w17 (.add (.add (.mul (.x 2) jet243) (.mul jet10 jet44)) (.add (.mul (.x 2) jet243) (.mul jet10 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) jet215) (.mul jet12 jet44)) (.add (.mul (.x 6) jet243) (.mul jet10 jet40))))) (.scale w18 (.add (.add (.mul (.x 3) jet249) (.mul jet21 jet41)) (.add (.mul (.x 7) jet212) (.mul jet22 jet35))))) (.scale w19 (.add (.add (.mul (.x 4) jet213) (.mul jet11 jet29)) (.add (.mul (.x 4) jet213) (.mul jet11 jet29))))) (.scale w20 (.add (.add (.mul (.x 4) jet215) (.mul jet12 jet29)) (.add (.mul (.x 6) jet213) (.mul jet11 jet40))))) (.scale w21 (.add (.add (.mul (.x 6) jet215) (.mul jet12 jet40)) (.add (.mul (.x 6) jet215) (.mul jet12 jet40))))) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet234) (.mul jet19 jet23)) (.add (.mul (.x 1) jet208) (.mul jet2 jet38)))) (.scale w1 (.add (.add (.mul (.x 0) jet244) (.mul jet1 jet23)) (.add (.mul (.x 5) jet208) (.mul jet2 jet39))))) (.scale w2 (.add (.add (.mul (.x 1) jet140) (.mul jet7 jet38)) (.add (.mul (.x 8) jet234) (.mul jet19 jet14))))) (.scale w3 (.add (.add (.mul (.x 3) jet239) (.mul jet5 jet41)) (.add (.mul (.x 6) jet238) (.mul jet6 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet140) (.mul jet7 jet39)) (.add (.mul (.x 8) jet244) (.mul jet1 jet14))))))) (.scale negOne raw285)))
def raw287 : Step := (.save (.add (.scale w1 raw286) (.scale w47 raw281)))
def raw288 : Step := (.save (.add (.add (.add (.add (.add (.scale w0 (.add (.add (.mul (.x 0) jet234) (.mul jet19 jet23)) (.add (.mul (.x 1) jet208) (.mul jet2 jet38)))) (.scale w1 (.add (.add (.mul (.x 0) jet244) (.mul jet1 jet23)) (.add (.mul (.x 5) jet208) (.mul jet2 jet39))))) (.scale w2 (.add (.add (.mul (.x 1) jet140) (.mul jet7 jet38)) (.add (.mul (.x 8) jet234) (.mul jet19 jet14))))) (.scale w3 (.add (.add (.mul (.x 3) jet239) (.mul jet5 jet41)) (.add (.mul (.x 6) jet238) (.mul jet6 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet140) (.mul jet7 jet39)) (.add (.mul (.x 8) jet244) (.mul jet1 jet14))))) (.add (.scale w1 raw287) (.scale w44 raw282))))
def data288 : Step.Table :=
  [(0,[]),
   (1,[(1,coef1571),(4096,coef1718)])]
def raw289 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet208) (.mul jet2 jet23)) (.add (.mul (.x 0) jet208) (.mul jet2 jet23)))) (.scale w17 (.add (.add (.mul (.x 2) jet235) (.mul jet4 jet44)) (.add (.mul (.x 2) jet235) (.mul jet4 jet44))))) (.scale w5 (.add (.add (.mul (.x 2) jet239) (.mul jet5 jet44)) (.add (.mul (.x 6) jet235) (.mul jet4 jet40))))) (.scale w18 (.add (.add (.mul (.x 3) jet237) (.mul jet3 jet41)) (.add (.mul (.x 7) jet238) (.mul jet6 jet35))))) (.scale w19 (.add (.add (.mul (.x 4) jet236) (.mul jet28 jet29)) (.add (.mul (.x 4) jet236) (.mul jet28 jet29))))) (.scale w20 (.add (.add (.mul (.x 4) jet239) (.mul jet5 jet29)) (.add (.mul (.x 6) jet236) (.mul jet28 jet40))))) (.scale w21 (.add (.add (.mul (.x 6) jet239) (.mul jet5 jet40)) (.add (.mul (.x 6) jet239) (.mul jet5 jet40))))) (.zero)))
def raw290 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw288) (.mul jet27 jet41)) (.add (.mul jet20 jet238) (.mul jet6 jet206))) (.add (.add (.mul (.x 4) raw289) (.mul jet143 jet29)) (.add (.mul jet2 jet236) (.mul jet28 jet208)))) (.add (.add (.mul (.x 5) raw271) (.mul jet54 jet39)) (.add (.mul jet23 jet244) (.mul jet1 jet90)))))
def raw291 : Step := (.wrap (.add (.add (.zero) (.scale negOne (.add (.add (.add (.add (.scale w0 (.add (.add (.add (.mul (.x 0) raw269) (.mul jet56 jet23)) (.add (.mul jet38 jet208) (.mul jet2 jet203))) (.add (.add (.mul (.x 1) raw271) (.mul jet54 jet38)) (.add (.mul jet23 jet234) (.mul jet19 jet90))))) (.scale w1 (.add (.add (.add (.mul (.x 0) raw275) (.mul jet57 jet23)) (.add (.mul jet39 jet208) (.mul jet2 jet79))) (.add (.add (.mul (.x 5) raw271) (.mul jet54 jet39)) (.add (.mul jet23 jet244) (.mul jet1 jet90)))))) (.scale w2 (.add (.add (.add (.mul (.x 1) raw279) (.mul jet67 jet38)) (.add (.mul jet14 jet234) (.mul jet19 jet136))) (.add (.add (.mul (.x 8) raw269) (.mul jet56 jet14)) (.add (.mul jet38 jet140) (.mul jet7 jet203)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw283) (.mul jet80 jet41)) (.add (.mul jet40 jet238) (.mul jet6 jet125))) (.add (.add (.mul (.x 6) raw284) (.mul jet55 jet40)) (.add (.mul jet41 jet239) (.mul jet5 jet127)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw279) (.mul jet67 jet39)) (.add (.mul jet14 jet244) (.mul jet1 jet136))) (.add (.add (.mul (.x 8) raw275) (.mul jet57 jet14)) (.add (.mul jet39 jet140) (.mul jet7 jet79)))))))) (.scale negOne raw290)))
def data291 : Step.Table :=
  [(3,[(66,coef2552),(192,coef2553),(4161,coef2554),(8256,coef2555),(262146,coef2556),
     (262272,coef2557),(266241,coef2558),(270336,coef2559),(524352,coef2560),(786432,coef2561),
     (16777281,coef2562),(16781376,coef2563),(17039361,coef2564),(17043456,coef2565),(33554496,coef2566),
     (33816576,coef2567),(1073741889,coef2568),(1073745984,coef2569),(1074003969,coef2570),(1074008064,coef2571),
     (1090519104,coef2572),(1090781184,coef2573),(2147483712,coef2574),(2147745792,coef2575),(68719476801,coef2576),
     (68719480896,coef2577),(68719738881,coef2578),(68719742976,coef2579),(68736254016,coef2580),(68736516096,coef2581),
     (69793218624,coef2582),(69793480704,coef2583),(137438953536,coef2584),(137439215616,coef2585)])]
def raw292 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet244) (.mul jet1 jet38)) (.add (.mul (.x 5) jet234) (.mul jet19 jet39)))) (.scale w40 (.add (.add (.mul (.x 2) jet235) (.mul jet4 jet44)) (.add (.mul (.x 2) jet235) (.mul jet4 jet44))))) (.scale w41 (.add (.add (.mul (.x 2) jet236) (.mul jet28 jet44)) (.add (.mul (.x 4) jet235) (.mul jet4 jet29))))) (.scale w42 (.add (.add (.mul (.x 4) jet236) (.mul jet28 jet29)) (.add (.mul (.x 4) jet236) (.mul jet28 jet29))))) (.scale w30 (.add (.add (.mul (.x 4) jet239) (.mul jet5 jet29)) (.add (.mul (.x 6) jet236) (.mul jet28 jet40))))) (.scale w43 (.add (.add (.mul (.x 6) jet239) (.mul jet5 jet40)) (.add (.mul (.x 6) jet239) (.mul jet5 jet40))))) (.scale w2 (.add (.add (.mul (.x 7) jet237) (.mul jet3 jet35)) (.add (.mul (.x 7) jet237) (.mul jet3 jet35))))) (.zero)))
def data292 : Step.Table :=
  [(0,[]),
   (1,[])]
def raw293 : Step := (.save (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet238) (.mul jet6 jet44)) (.add (.mul (.x 3) jet235) (.mul jet4 jet41)))) (.scale w24 (.add (.add (.mul (.x 2) jet237) (.mul jet3 jet44)) (.add (.mul (.x 7) jet235) (.mul jet4 jet35))))) (.zero)))
def data293 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[])]
def raw294 : Step := (.save (.add (.add (.add (.add (.scale w1 (.add (.add (.mul (.x 0) jet244) (.mul jet1 jet23)) (.add (.mul (.x 5) jet208) (.mul jet2 jet39)))) (.scale w1 (.add (.add (.mul (.x 2) jet237) (.mul jet3 jet44)) (.add (.mul (.x 7) jet235) (.mul jet4 jet35))))) (.scale w3 (.add (.add (.mul (.x 3) jet239) (.mul jet5 jet41)) (.add (.mul (.x 6) jet238) (.mul jet6 jet40))))) (.scale w1 (.add (.add (.mul (.x 5) jet140) (.mul jet7 jet39)) (.add (.mul (.x 8) jet244) (.mul jet1 jet14))))) (.scale w44 raw282)))
def data294 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,w35),(4160,coef1122),(262145,w24),(266240,coef1123),(16777280,coef282),
     (17039360,coef163),(1073741888,coef2586),(1074003968,coef381),(68719476800,coef775)])]
def raw295 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.add (.mul (.x 1) jet244) (.mul jet1 jet38)) (.add (.mul (.x 5) jet234) (.mul jet19 jet39)))) (.scale w28 (.add (.add (.mul (.x 2) jet235) (.mul jet4 jet44)) (.add (.mul (.x 2) jet235) (.mul jet4 jet44))))) (.scale w29 (.add (.add (.mul (.x 2) jet236) (.mul jet28 jet44)) (.add (.mul (.x 4) jet235) (.mul jet4 jet29))))) (.scale w30 (.add (.add (.mul (.x 2) jet239) (.mul jet5 jet44)) (.add (.mul (.x 6) jet235) (.mul jet4 jet40))))) (.scale w31 (.add (.add (.mul (.x 4) jet236) (.mul jet28 jet29)) (.add (.mul (.x 4) jet236) (.mul jet28 jet29))))) (.scale w32 (.add (.add (.mul (.x 6) jet239) (.mul jet5 jet40)) (.add (.mul (.x 6) jet239) (.mul jet5 jet40))))) (.scale w1 (.add (.add (.mul (.x 8) jet140) (.mul jet7 jet14)) (.add (.mul (.x 8) jet140) (.mul jet7 jet14))))) (.zero)))
def raw296 : Step := (.save (.add (.add (.add (.add (.mul (.x 3) raw294) (.mul jet18 jet41)) (.add (.mul jet13 jet238) (.mul jet6 jet138))) (.add (.add (.mul (.x 4) raw295) (.mul jet115 jet29)) (.add (.mul jet7 jet236) (.mul jet28 jet140)))) (.add (.add (.mul (.x 5) raw279) (.mul jet67 jet39)) (.add (.mul jet14 jet244) (.mul jet1 jet136)))))
def raw297 : Step := (.wrap (.add (.add (.zero) (.scale negOne (.add (.add (.add (.scale w1 (.add (.add (.add (.mul (.x 0) raw275) (.mul jet57 jet23)) (.add (.mul jet39 jet208) (.mul jet2 jet79))) (.add (.add (.mul (.x 5) raw271) (.mul jet54 jet39)) (.add (.mul jet23 jet244) (.mul jet1 jet90))))) (.scale w1 (.add (.add (.add (.mul (.x 2) raw292) (.mul jet68 jet44)) (.add (.mul jet35 jet235) (.mul jet4 jet92))) (.add (.add (.mul (.x 7) raw293) (.mul jet81 jet35)) (.add (.mul jet44 jet237) (.mul jet3 jet94)))))) (.scale w3 (.add (.add (.add (.mul (.x 3) raw283) (.mul jet80 jet41)) (.add (.mul jet40 jet238) (.mul jet6 jet125))) (.add (.add (.mul (.x 6) raw284) (.mul jet55 jet40)) (.add (.mul jet41 jet239) (.mul jet5 jet127)))))) (.scale w1 (.add (.add (.add (.mul (.x 5) raw279) (.mul jet67 jet39)) (.add (.mul jet14 jet244) (.mul jet1 jet136))) (.add (.add (.mul (.x 8) raw275) (.mul jet57 jet14)) (.add (.mul jet39 jet140) (.mul jet7 jet79)))))))) (.scale negOne raw296)))
def data297 : Step.Table :=
  [(3,[(66,coef2587),(192,coef2588),(4161,coef2589),(8256,coef2590),(262146,coef1131),
     (262272,coef2591),(266241,coef2592),(270336,coef2593),(524352,coef2594),(786432,coef1136),
     (16777281,coef2595),(16781376,coef2596),(17039361,coef2597),(17043456,coef2598),(33554496,coef2599),
     (33816576,coef2600),(1073741889,coef2601),(1073745984,coef2602),(1074003969,coef2603),(1074008064,coef2604),
     (1090519104,coef2605),(1090781184,coef2606),(2147483712,coef2607),(2147745792,coef2608),(68719476801,coef2609),
     (68719480896,coef2610),(68719738881,coef2611),(68719742976,coef2612),(68736254016,coef2613),(68736516096,coef2614),
     (69793218624,coef2615),(69793480704,coef187),(137438953536,coef1158)])]
def raw298 : Step := (.save (.add (.add (.add (.mul (.x 3) jet243) (.mul jet10 jet41)) (.add (.mul (.x 4) jet235) (.mul jet4 jet29))) (.add (.mul (.x 5) jet94) (.mul jet44 jet39))))
def raw299 : Step := (.save (.add (.add (.add (.scale w24 (.add (.add (.mul (.x 2) jet212) (.mul jet22 jet44)) (.add (.mul (.x 3) jet243) (.mul jet10 jet41)))) (.scale w24 (.add (.add (.mul (.x 2) jet249) (.mul jet21 jet44)) (.add (.mul (.x 7) jet243) (.mul jet10 jet35))))) (.scale negOne (.add (.add (.add (.scale w10 (.add (.add (.mul (.x 0) jet127) (.mul jet41 jet23)) (.add (.mul (.x 3) jet90) (.mul jet23 jet41)))) (.scale w10 (.add (.add (.mul (.x 1) jet125) (.mul jet40 jet38)) (.add (.mul (.x 6) jet203) (.mul jet38 jet40))))) (.scale w0 (.add (.add (.mul (.x 2) jet79) (.mul jet39 jet44)) (.add (.mul (.x 5) jet94) (.mul jet44 jet39))))) (.scale w10 (.add (.add (.mul (.x 3) jet136) (.mul jet14 jet41)) (.add (.mul (.x 8) jet127) (.mul jet41 jet14))))))) (.scale negOne raw298)))
def raw300 : Step := (.save (.scale w56 raw299))
def data300 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef2616),(4160,coef2617),(262145,coef2618),(266240,coef770),(16777280,coef2619),
     (17039360,coef318),(1073741888,coef2620),(1074003968,coef1124),(68719476800,coef2621)])]
def raw301 : Step := (.wrap (.add (.add (.add (.mul (.x 0) jet231) (.mul jet146 jet23)) (.add (.mul (.x 1) raw270) (.mul jet32 jet38))) (.add (.mul (.x 2) raw300) (.mul jet89 jet44))))
def data301 : Step.Table :=
  [(3,[(66,coef2622),(192,coef2623),(4161,coef2624),(8256,coef2625),(262146,coef854),
     (262272,coef2626),(266241,coef2627),(270336,coef2628),(524352,coef2629),(786432,coef615),
     (16777281,coef2630),(16781376,coef2631),(17039361,coef2632),(17043456,coef2633),(33554496,coef2634),
     (33816576,coef2635),(1073741889,coef2636),(1073745984,coef2637),(1074003969,coef2638),(1074008064,coef2639),
     (1090519104,coef2640),(1090781184,coef2641),(2147483712,coef2642),(2147745792,coef2643),(68719476801,coef2644),
     (68719480896,coef2645),(68719738881,coef2646),(68719742976,coef2647),(68736254016,coef2648),(68736516096,coef2649),
     (69793218624,coef2650),(69793480704,coef2651),(137438953536,coef2652),(137439215616,coef578)])]
def raw302 : Step := (.save (.add (.scale w47 jet219) (.scale w44 jet230)))
def data302 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(2,coef610),(128,coef2653),(4097,coef2654),(8192,coef2655),(262208,coef2656),
     (524288,coef837),(16777217,coef2657),(16781312,coef2658),(33554432,coef2659),(1073741825,coef2660),
     (1073745920,coef2661),(1090519040,coef2662),(2147483648,coef2663)]),
   (3,[(66,coef2664),(192,coef2665),(4161,coef2666),(8256,coef2667),(262146,coef326),
     (262272,coef2668),(266241,coef2669),(270336,coef2670),(524352,coef2671),(786432,coef321),
     (16777281,coef2672),(16781376,coef2673),(17039361,coef2674),(17043456,coef2675),(33554496,coef2676),
     (33816576,coef2677),(1073741889,coef2678),(1073745984,coef2679),(1074003969,coef2680),(1074008064,coef2681),
     (1090519104,coef2682),(1090781184,coef2683),(2147483712,coef2684),(2147745792,coef2685),(68719476801,coef2686),
     (68719480896,coef2687),(68719738881,coef2688),(68719742976,coef2689),(68736254016,coef2690),(68736516096,coef2691),
     (69793218624,coef2692),(69793480704,coef2693),(137438953536,coef2694)])]
def raw303 : Step := (.save (.add (.add (.add (.mul (.x 6) jet249) (.mul jet21 jet40)) (.add (.mul (.x 7) jet237) (.mul jet3 jet35))) (.add (.mul (.x 8) jet92) (.mul jet35 jet14))))
def raw304 : Step := (.save (.add (.add (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.add (.mul (.x 1) jet244) (.mul jet1 jet38)) (.add (.mul (.x 5) jet234) (.mul jet19 jet39)))) (.scale w40 (.add (.add (.mul (.x 2) jet235) (.mul jet4 jet44)) (.add (.mul (.x 2) jet235) (.mul jet4 jet44))))) (.scale w41 (.add (.add (.mul (.x 2) jet236) (.mul jet28 jet44)) (.add (.mul (.x 4) jet235) (.mul jet4 jet29))))) (.scale w42 (.add (.add (.mul (.x 4) jet236) (.mul jet28 jet29)) (.add (.mul (.x 4) jet236) (.mul jet28 jet29))))) (.scale w30 (.add (.add (.mul (.x 4) jet239) (.mul jet5 jet29)) (.add (.mul (.x 6) jet236) (.mul jet28 jet40))))) (.scale w43 (.add (.add (.mul (.x 6) jet239) (.mul jet5 jet40)) (.add (.mul (.x 6) jet239) (.mul jet5 jet40))))) (.scale w2 (.add (.add (.mul (.x 7) jet237) (.mul jet3 jet35)) (.add (.mul (.x 7) jet237) (.mul jet3 jet35))))) (.scale negOne (.add (.add (.scale w2 (.add (.add (.mul (.x 0) jet92) (.mul jet35 jet23)) (.add (.mul (.x 7) jet90) (.mul jet23 jet35)))) (.scale w2 (.add (.add (.mul (.x 1) jet125) (.mul jet40 jet38)) (.add (.mul (.x 6) jet203) (.mul jet38 jet40))))) (.scale w0 (.add (.add (.mul (.x 7) jet136) (.mul jet14 jet35)) (.add (.mul (.x 8) jet92) (.mul jet35 jet14))))))) (.scale negOne raw303)))
def raw305 : Step := (.save (.add (.scale w56 raw299) (.scale w1 raw304)))
def data305 : Step.Table :=
  [(0,[]),
   (1,[]),
   (2,[(65,coef2695),(4160,coef2696),(262145,coef2697),(266240,coef2698),(16777280,coef2699),
     (17039360,coef822),(1074003968,coef723)])]
def raw306 : Step := (.wrap (.add (.add (.add (.mul (.x 0) raw302) (.mul jet109 jet23)) (.add (.mul (.x 1) raw278) (.mul jet66 jet38))) (.add (.mul (.x 2) raw305) (.mul jet120 jet44))))
def data306 : Step.Table :=
  [(3,[(66,coef2700),(192,coef2701),(4161,coef2702),(8256,coef2703),(262146,coef670),
     (262272,coef2704),(266241,coef2705),(270336,coef2706),(524352,coef2707),(786432,coef615),
     (16777281,coef2708),(16781376,coef2709),(17039361,coef2710),(17043456,coef2711),(33554496,coef2712),
     (33816576,coef2713),(1073741889,coef2714),(1073745984,coef2715),(1074003969,coef2716),(1074008064,coef2717),
     (1090519104,coef2718),(1090781184,coef2719),(2147483712,coef2720),(2147745792,coef2721),(68719476801,coef2722),
     (68719480896,coef2723),(68719738881,coef2724),(68719742976,coef2725),(68736254016,coef2726),(68736516096,coef2727),
     (69793218624,coef2728),(69793480704,coef2729),(137438953536,coef2730)])]

theorem batch05 :
    ((((raw260.verify data260 &&
    (raw261.verify data261 &&
    raw262.verify data262)) &&
    (raw263.verify data263 &&
    (raw265.verify data265 &&
    raw268.verify data268))) &&
    ((raw269.verify data269 &&
    (raw270.verify data270 &&
    raw271.verify data271)) &&
    ((raw274.verify data274 &&
    raw275.verify data275) &&
    (raw278.verify data278 &&
    raw279.verify data279)))) &&
    (((raw282.verify data282 &&
    (raw283.verify data283 &&
    raw284.verify data284)) &&
    ((raw288.verify data288 &&
    raw291.verify data291) &&
    (raw292.verify data292 &&
    raw293.verify data293))) &&
    ((raw294.verify data294 &&
    (raw297.verify data297 &&
    raw300.verify data300)) &&
    ((raw301.verify data301 &&
    raw302.verify data302) &&
    (raw305.verify data305 &&
    raw306.verify data306))))) = true := by
  decide +kernel

def jet260 : Step := raw260.supply data260 (Step.lhs (Step.lhs (Step.lhs (Step.lhs batch05))))
def jet261 : Step := raw261.supply data261 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch05)))))
def jet262 : Step := raw262.supply data262 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.lhs batch05)))))
def jet263 : Step := raw263.supply data263 (Step.lhs (Step.rhs (Step.lhs (Step.lhs batch05))))
def jet265 : Step := raw265.supply data265 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch05)))))
def jet268 : Step := raw268.supply data268 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.lhs batch05)))))
def jet269 : Step := raw269.supply data269 (Step.lhs (Step.lhs (Step.rhs (Step.lhs batch05))))
def jet270 : Step := raw270.supply data270 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch05)))))
def jet271 : Step := raw271.supply data271 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.lhs batch05)))))
def jet274 : Step := raw274.supply data274 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch05)))))
def jet275 : Step := raw275.supply data275 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.lhs batch05)))))
def jet278 : Step := raw278.supply data278 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch05)))))
def jet279 : Step := raw279.supply data279 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.lhs batch05)))))
def jet282 : Step := raw282.supply data282 (Step.lhs (Step.lhs (Step.lhs (Step.rhs batch05))))
def jet283 : Step := raw283.supply data283 (Step.lhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch05)))))
def jet284 : Step := raw284.supply data284 (Step.rhs (Step.rhs (Step.lhs (Step.lhs (Step.rhs batch05)))))
def jet288 : Step := raw288.supply data288 (Step.lhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch05)))))
def jet291 : Step := raw291.supply data291 (Step.rhs (Step.lhs (Step.rhs (Step.lhs (Step.rhs batch05)))))
def jet292 : Step := raw292.supply data292 (Step.lhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch05)))))
def jet293 : Step := raw293.supply data293 (Step.rhs (Step.rhs (Step.rhs (Step.lhs (Step.rhs batch05)))))
def jet294 : Step := raw294.supply data294 (Step.lhs (Step.lhs (Step.rhs (Step.rhs batch05))))
def jet297 : Step := raw297.supply data297 (Step.lhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch05)))))
def jet300 : Step := raw300.supply data300 (Step.rhs (Step.rhs (Step.lhs (Step.rhs (Step.rhs batch05)))))
def jet301 : Step := raw301.supply data301 (Step.lhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch05)))))
def jet302 : Step := raw302.supply data302 (Step.rhs (Step.lhs (Step.rhs (Step.rhs (Step.rhs batch05)))))
def jet305 : Step := raw305.supply data305 (Step.lhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch05)))))
def jet306 : Step := raw306.supply data306 (Step.rhs (Step.rhs (Step.rhs (Step.rhs (Step.rhs batch05)))))

end
end Ericksen.AppendixJ.Contact
