import IndexOne.Check

/-!
Each entry below is a binary cut mask, least significant bit first.
The kernel checks the decoded words directly, including connectivity,
so we only need a supply of valid examples and no completeness theorem.
The masks are strictly increasing within a row. Checks are split into
small batches to bound the kernel's memory usage.
-/

namespace Seaweed.Certificate

private def separated : Word → Bool
  | [] => true
  | a :: w => (a.isNone || w.head?.join.isNone) && separated w

private theorem irred_of_sep {w : Word} (hs : separated w = true) : Irred w := by
  intro u v e
  subst w
  induction u with
  | nil => simp [Joint, Ends]
  | cons a u ih =>
    rw [List.cons_append, separated, Bool.and_eq_true] at hs
    cases u with
    | nil =>
      rintro ⟨b, he, hb⟩
      simp [Ends] at he
      unfold Starts at hb
      simp [he, hb] at hs
    | cons x l =>
      apply ih hs.2

private def accept (k : Nat) (w : Word) : Bool :=
  (w.length == k) && (w.head? == some (some true)) && w.getLast?.join.isSome &&
    separated w && (Total w == 2) && check w

def table : List Nat := [0,1,0,0,1,0,3,0,4,2,13,4,14,14,49,30,73,58,181,154,324]

def T (k : Nat) := table[k]?.getD 0


private def decode (b : Bool) : Nat → Nat → Word
  | 0, _ => []
  | k+1, m => (if m % 2 == 1 then some b else none) :: decode (!b) k (m / 2)

private def pack : Word → Nat
  | [] => 0
  | a :: w => (if a.isSome then 1 else 0) + 2 * pack w

private def inc (lo : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => (lo < m) && inc m ms

private def valid (k m : Nat) : Bool :=
  let w := decode true k m
  (pack w == m) && accept k w

private theorem verified (k : Nat) (ms : List Nat) (lo : Nat)
    (hi : inc lo ms = true) (hv : ms.all (valid k) = true) :
    (ms.map (decode true k)).Nodup ∧
    ∀ w ∈ ms.map (decode true k), lo < pack w ∧ accept k w = true := by
  induction ms generalizing lo with
  | nil => simp
  | cons m ms ih =>
    simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [List.all_cons, Bool.and_eq_true] at hv
    have h := ih m hi.2 hv.2
    have hm := hv.1
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hm
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨fun ha => ?_, h.1⟩, ?_⟩
    · have hb := (h.2 _ ha).1
      rw [hm.1] at hb
      exact Nat.lt_irrefl _ hb
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hm.1.symm ▸ hi.1, hm.2⟩
      · exact ⟨Nat.lt_trans hi.1 (h.2 w hw).1, (h.2 w hw).2⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option Elab.async false

private def m1_0 : List Nat := [1]
private def row1 := m1_0
private theorem hm1_0 : m1_0.all (valid 1) = true := by decide +kernel
private theorem checked1 : row1.all (valid 1) = true := by
  simp only [row1, List.all_append, hm1_0, Bool.and_self]

private def m4_0 : List Nat := [9]
private def row4 := m4_0
private theorem hm4_0 : m4_0.all (valid 4) = true := by decide +kernel
private theorem checked4 : row4.all (valid 4) = true := by
  simp only [row4, List.all_append, hm4_0, Bool.and_self]

private def m6_0 : List Nat := [33, 37, 41]
private def row6 := m6_0
private theorem hm6_0 : m6_0.all (valid 6) = true := by decide +kernel
private theorem checked6 : row6.all (valid 6) = true := by
  simp only [row6, List.all_append, hm6_0, Bool.and_self]

private def m8_0 : List Nat := [129, 137, 145, 165]
private def row8 := m8_0
private theorem hm8_0 : m8_0.all (valid 8) = true := by decide +kernel
private theorem checked8 : row8.all (valid 8) = true := by
  simp only [row8, List.all_append, hm8_0, Bool.and_self]

private def m9_0 : List Nat := [265, 289]
private def row9 := m9_0
private theorem hm9_0 : m9_0.all (valid 9) = true := by decide +kernel
private theorem checked9 : row9.all (valid 9) = true := by
  simp only [row9, List.all_append, hm9_0, Bool.and_self]

private def m10_0 : List Nat := [513, 517, 521, 529, 545, 549, 553, 577, 585, 593]
private def m10_1 : List Nat := [641, 645, 657]
private def row10 := m10_0 ++ m10_1
private theorem hm10_0 : m10_0.all (valid 10) = true := by decide +kernel
private theorem hm10_1 : m10_1.all (valid 10) = true := by decide +kernel
private theorem checked10 : row10.all (valid 10) = true := by
  simp only [row10, List.all_append, hm10_0, hm10_1, Bool.and_self]

private def m11_0 : List Nat := [1061, 1065, 1185, 1313]
private def row11 := m11_0
private theorem hm11_0 : m11_0.all (valid 11) = true := by decide +kernel
private theorem checked11 : row11.all (valid 11) = true := by
  simp only [row11, List.all_append, hm11_0, Bool.and_self]

private def m12_0 : List Nat := [2049, 2057, 2085, 2185, 2193, 2213, 2305, 2321, 2341, 2581]
private def m12_1 : List Nat := [2625, 2633, 2641, 2693]
private def row12 := m12_0 ++ m12_1
private theorem hm12_0 : m12_0.all (valid 12) = true := by decide +kernel
private theorem hm12_1 : m12_1.all (valid 12) = true := by decide +kernel
private theorem checked12 : row12.all (valid 12) = true := by
  simp only [row12, List.all_append, hm12_0, hm12_1, Bool.and_self]

private def m13_0 : List Nat := [4105, 4129, 4137, 4225, 4233, 4241, 4261, 4361, 4385, 4609]
private def m13_1 : List Nat := [4625, 4641, 4737, 5281]
private def row13 := m13_0 ++ m13_1
private theorem hm13_0 : m13_0.all (valid 13) = true := by decide +kernel
private theorem hm13_1 : m13_1.all (valid 13) = true := by decide +kernel
private theorem checked13 : row13.all (valid 13) = true := by
  simp only [row13, List.all_append, hm13_0, hm13_1, Bool.and_self]

private def m14_0 : List Nat := [8193, 8197, 8201, 8209, 8225, 8229, 8233, 8257, 8261, 8265]
private def m14_1 : List Nat := [8321, 8325, 8329, 8337, 8449, 8457, 8481, 8705, 8709, 8713]
private def m14_2 : List Nat := [8721, 8741, 8769, 8777, 8785, 8841, 8849, 9217, 9225, 9233]
private def m14_3 : List Nat := [9249, 9281, 9297, 9345, 9349, 9361, 9473, 10241, 10245, 10257]
private def m14_4 : List Nat := [10305, 10309, 10313, 10369, 10373, 10497, 10513, 10533, 10773]
private def row14 := m14_0 ++ m14_1 ++ m14_2 ++ m14_3 ++ m14_4
private theorem hm14_0 : m14_0.all (valid 14) = true := by decide +kernel
private theorem hm14_1 : m14_1.all (valid 14) = true := by decide +kernel
private theorem hm14_2 : m14_2.all (valid 14) = true := by decide +kernel
private theorem hm14_3 : m14_3.all (valid 14) = true := by decide +kernel
private theorem hm14_4 : m14_4.all (valid 14) = true := by decide +kernel
private theorem checked14 : row14.all (valid 14) = true := by
  simp only [row14, List.all_append, hm14_0, hm14_1, hm14_2, hm14_3, hm14_4, Bool.and_self]

private def m15_0 : List Nat := [16417, 16421, 16545, 16549, 16553, 16673, 16897, 16905, 16933, 16961]
private def m15_1 : List Nat := [16969, 16977, 17025, 17033, 17041, 17445, 17449, 17569, 17697, 18465]
private def m15_2 : List Nat := [18593, 18721, 18949, 18961, 19073, 20521, 20993, 21009, 21025, 21121]
private def row15 := m15_0 ++ m15_1 ++ m15_2
private theorem hm15_0 : m15_0.all (valid 15) = true := by decide +kernel
private theorem hm15_1 : m15_1.all (valid 15) = true := by decide +kernel
private theorem hm15_2 : m15_2.all (valid 15) = true := by decide +kernel
private theorem checked15 : row15.all (valid 15) = true := by
  simp only [row15, List.all_append, hm15_0, hm15_1, hm15_2, Bool.and_self]

private def m16_0 : List Nat := [32769, 32777, 32785, 32805, 32897, 32913, 32933, 33025, 33033, 33061]
private def m16_1 : List Nat := [33285, 33301, 33317, 33345, 33353, 33361, 33413, 33825, 33829, 33833]
private def m16_2 : List Nat := [33953, 34081, 34817, 34825, 34833, 34853, 34953, 34961, 35073, 35089]
private def m16_3 : List Nat := [35109, 35333, 35365, 35393, 35401, 35409, 36865, 36873, 36881, 36901]
private def m16_4 : List Nat := [36993, 37137, 37397, 37441, 37449, 37457, 37509, 37921, 40965, 41025]
private def m16_5 : List Nat := [41041, 41093, 41221, 41253, 41281, 41285, 41289, 41493, 41605, 41985]
private def m16_6 : List Nat := [41993, 42001, 42017, 42049, 42065, 42113, 42117, 42129, 42241, 43029]
private def m16_7 : List Nat := [43073, 43077, 43081]
private def row16 := m16_0 ++ m16_1 ++ m16_2 ++ m16_3 ++ m16_4 ++ m16_5 ++ m16_6 ++ m16_7
private theorem hm16_0 : m16_0.all (valid 16) = true := by decide +kernel
private theorem hm16_1 : m16_1.all (valid 16) = true := by decide +kernel
private theorem hm16_2 : m16_2.all (valid 16) = true := by decide +kernel
private theorem hm16_3 : m16_3.all (valid 16) = true := by decide +kernel
private theorem hm16_4 : m16_4.all (valid 16) = true := by decide +kernel
private theorem hm16_5 : m16_5.all (valid 16) = true := by decide +kernel
private theorem hm16_6 : m16_6.all (valid 16) = true := by decide +kernel
private theorem hm16_7 : m16_7.all (valid 16) = true := by decide +kernel
private theorem checked16 : row16.all (valid 16) = true := by
  simp only [row16, List.all_append, hm16_0, hm16_1, hm16_2, hm16_3, hm16_4, hm16_5, hm16_6, hm16_7, Bool.and_self]

private def m17_0 : List Nat := [65545, 65577, 65665, 65673, 65681, 65801, 65825, 66049, 66057, 66065]
private def m17_1 : List Nat := [66081, 66089, 66193, 66213, 66721, 67593, 67601, 67621, 67713, 67721]
private def m17_2 : List Nat := [67729, 67841, 67857, 67877, 68133, 68161, 68169, 68177, 69665, 69761]
private def m17_3 : List Nat := [69769, 69777, 69797, 69921, 70145, 70161, 70177, 70273, 70817, 73729]
private def m17_4 : List Nat := [73761, 73857, 73985, 74241, 74257, 74273, 74913, 75777, 75905, 76293]
private def m17_5 : List Nat := [82085, 82089, 84001, 84129, 84257, 84485, 84497, 84609]
private def row17 := m17_0 ++ m17_1 ++ m17_2 ++ m17_3 ++ m17_4 ++ m17_5
private theorem hm17_0 : m17_0.all (valid 17) = true := by decide +kernel
private theorem hm17_1 : m17_1.all (valid 17) = true := by decide +kernel
private theorem hm17_2 : m17_2.all (valid 17) = true := by decide +kernel
private theorem hm17_3 : m17_3.all (valid 17) = true := by decide +kernel
private theorem hm17_4 : m17_4.all (valid 17) = true := by decide +kernel
private theorem hm17_5 : m17_5.all (valid 17) = true := by decide +kernel
private theorem checked17 : row17.all (valid 17) = true := by
  simp only [row17, List.all_append, hm17_0, hm17_1, hm17_2, hm17_3, hm17_4, hm17_5, Bool.and_self]

private def m18_0 : List Nat := [131073, 131077, 131081, 131105, 131109, 131113, 131137, 131145, 131153, 131205]
private def m18_1 : List Nat := [131209, 131217, 131329, 131345, 131361, 131585, 131593, 131601, 131617, 131625]
private def m18_2 : List Nat := [131649, 131657, 131665, 131713, 131717, 131729, 132101, 132105, 132133, 132137]
private def m18_3 : List Nat := [132169, 132225, 132229, 132241, 132353, 132361, 132385, 133121, 133125, 133129]
private def m18_4 : List Nat := [133185, 133189, 133193, 133253, 133265, 133377, 133393, 133413, 133653, 135169]
private def m18_5 : List Nat := [135177, 135201, 135305, 135313, 135333, 135425, 135457, 135681, 135697, 135713]
private def m18_6 : List Nat := [135809, 136353, 139269, 139273, 139281, 139301, 139333, 139337, 139345, 139401]
private def m18_7 : List Nat := [139409, 139521, 139529, 139553, 139777, 139781, 139785, 139813, 139841, 139849]
private def m18_8 : List Nat := [139857, 139913, 140289, 140297, 140305, 140321, 140353, 140369, 140417, 140421]
private def m18_9 : List Nat := [140433, 140545, 141313, 141321, 141329, 141457, 141569, 141585, 141605, 147457]
private def m18_10 : List Nat := [147473, 147489, 147493, 147497, 147521, 147537, 147585, 147593, 147601, 147713]
private def m18_11 : List Nat := [147729, 147973, 147985, 148097, 148481, 148489, 148497, 148513, 148753, 149505]
private def m18_12 : List Nat := [149509, 149521, 149569, 149573, 149577, 149633, 149637, 149761, 149777, 149797]
private def m18_13 : List Nat := [150037, 151553, 151561, 151681, 151809, 163841, 163857, 163905, 163909, 163913]
private def m18_14 : List Nat := [163969, 163973, 164105, 164113, 164373, 164865, 164869, 164929, 164933, 164937]
private def m18_15 : List Nat := [164993, 164997, 165009, 165121, 165157, 165893, 165905, 165953, 165957, 165961]
private def m18_16 : List Nat := [166021, 166421, 167937, 167945, 167953, 167973, 168065, 168209, 168469, 168513]
private def m18_17 : List Nat := [168521, 168529, 168581, 168993, 172117, 172293, 172325, 172353, 172357, 172361]
private def m18_18 : List Nat := [174101]
private def row18 := m18_0 ++ m18_1 ++ m18_2 ++ m18_3 ++ m18_4 ++ m18_5 ++ m18_6 ++ m18_7 ++ m18_8 ++ m18_9 ++ m18_10 ++ m18_11 ++ m18_12 ++ m18_13 ++ m18_14 ++ m18_15 ++ m18_16 ++ m18_17 ++ m18_18
private theorem hm18_0 : m18_0.all (valid 18) = true := by decide +kernel
private theorem hm18_1 : m18_1.all (valid 18) = true := by decide +kernel
private theorem hm18_2 : m18_2.all (valid 18) = true := by decide +kernel
private theorem hm18_3 : m18_3.all (valid 18) = true := by decide +kernel
private theorem hm18_4 : m18_4.all (valid 18) = true := by decide +kernel
private theorem hm18_5 : m18_5.all (valid 18) = true := by decide +kernel
private theorem hm18_6 : m18_6.all (valid 18) = true := by decide +kernel
private theorem hm18_7 : m18_7.all (valid 18) = true := by decide +kernel
private theorem hm18_8 : m18_8.all (valid 18) = true := by decide +kernel
private theorem hm18_9 : m18_9.all (valid 18) = true := by decide +kernel
private theorem hm18_10 : m18_10.all (valid 18) = true := by decide +kernel
private theorem hm18_11 : m18_11.all (valid 18) = true := by decide +kernel
private theorem hm18_12 : m18_12.all (valid 18) = true := by decide +kernel
private theorem hm18_13 : m18_13.all (valid 18) = true := by decide +kernel
private theorem hm18_14 : m18_14.all (valid 18) = true := by decide +kernel
private theorem hm18_15 : m18_15.all (valid 18) = true := by decide +kernel
private theorem hm18_16 : m18_16.all (valid 18) = true := by decide +kernel
private theorem hm18_17 : m18_17.all (valid 18) = true := by decide +kernel
private theorem hm18_18 : m18_18.all (valid 18) = true := by decide +kernel
private theorem checked18 : row18.all (valid 18) = true := by
  simp only [row18, List.all_append, hm18_0, hm18_1, hm18_2, hm18_3, hm18_4, hm18_5, hm18_6, hm18_7, hm18_8, hm18_9, hm18_10, hm18_11, hm18_12, hm18_13, hm18_14, hm18_15, hm18_16, hm18_17, hm18_18, Bool.and_self]

private def m19_0 : List Nat := [262177, 262181, 262185, 262305, 262309, 262433, 262661, 262665, 262673, 262689]
private def m19_1 : List Nat := [262693, 262721, 262729, 262737, 262785, 262789, 262793, 263205, 263209, 263329]
private def m19_2 : List Nat := [263457, 264225, 264229, 264233, 264357, 264481, 264705, 264713, 264721, 264737]
private def m19_3 : List Nat := [264745, 264769, 264777, 264785, 264849, 266273, 266281, 266529, 266753, 266769]
private def m19_4 : List Nat := [266785, 266881, 270337, 270341, 270345, 270373, 270401, 270417, 270465, 270473]
private def m19_5 : List Nat := [270481, 270601, 270625, 270849, 270857, 270885, 270913, 270921, 270929, 270977]
private def m19_6 : List Nat := [270985, 271361, 271369, 271377, 271393, 271425, 271441, 271489, 271493, 271505]
private def m19_7 : List Nat := [271617, 272385, 272389, 272393, 272401, 272529, 272641, 272657, 272677, 278569]
private def m19_8 : List Nat := [278689, 278817, 279041, 279049, 279077, 279105, 279113, 279121, 279169, 279177]
private def m19_9 : List Nat := [279185, 279713, 280609, 280737, 280865, 281093, 281105, 281217, 282657, 282913]
private def m19_10 : List Nat := [283137, 283153, 283169, 283265, 294945, 295073, 295201, 295425, 295429, 295441]
private def m19_11 : List Nat := [295457, 295553, 295969, 296993, 297473, 297489, 297505, 299049, 299521, 299537]
private def m19_12 : List Nat := [299553, 299649, 303105, 303121, 303169, 303173, 303177, 303233, 303361, 303621]
private def m19_13 : List Nat := [303745, 305157, 327713, 327841, 327849, 328193, 328201, 328233, 328337, 328357]
private def m19_14 : List Nat := [330017, 330241, 331817, 335873, 335905, 336001, 336129, 336385, 336401, 336417]
private def m19_15 : List Nat := [337057, 337921, 338049, 338437]
private def row19 := m19_0 ++ m19_1 ++ m19_2 ++ m19_3 ++ m19_4 ++ m19_5 ++ m19_6 ++ m19_7 ++ m19_8 ++ m19_9 ++ m19_10 ++ m19_11 ++ m19_12 ++ m19_13 ++ m19_14 ++ m19_15
private theorem hm19_0 : m19_0.all (valid 19) = true := by decide +kernel
private theorem hm19_1 : m19_1.all (valid 19) = true := by decide +kernel
private theorem hm19_2 : m19_2.all (valid 19) = true := by decide +kernel
private theorem hm19_3 : m19_3.all (valid 19) = true := by decide +kernel
private theorem hm19_4 : m19_4.all (valid 19) = true := by decide +kernel
private theorem hm19_5 : m19_5.all (valid 19) = true := by decide +kernel
private theorem hm19_6 : m19_6.all (valid 19) = true := by decide +kernel
private theorem hm19_7 : m19_7.all (valid 19) = true := by decide +kernel
private theorem hm19_8 : m19_8.all (valid 19) = true := by decide +kernel
private theorem hm19_9 : m19_9.all (valid 19) = true := by decide +kernel
private theorem hm19_10 : m19_10.all (valid 19) = true := by decide +kernel
private theorem hm19_11 : m19_11.all (valid 19) = true := by decide +kernel
private theorem hm19_12 : m19_12.all (valid 19) = true := by decide +kernel
private theorem hm19_13 : m19_13.all (valid 19) = true := by decide +kernel
private theorem hm19_14 : m19_14.all (valid 19) = true := by decide +kernel
private theorem hm19_15 : m19_15.all (valid 19) = true := by decide +kernel
private theorem checked19 : row19.all (valid 19) = true := by
  simp only [row19, List.all_append, hm19_0, hm19_1, hm19_2, hm19_3, hm19_4, hm19_5, hm19_6, hm19_7, hm19_8, hm19_9, hm19_10, hm19_11, hm19_12, hm19_13, hm19_14, hm19_15, Bool.and_self]

private def m20_0 : List Nat := [524289, 524297, 524305, 524325, 524417, 524425, 524433, 524453, 524553, 524581]
private def m20_1 : List Nat := [524805, 524821, 524837, 524865, 524873, 524881, 525345, 525473, 526345, 526353]
private def m20_2 : List Nat := [526373, 526465, 526501, 526593, 526609, 526629, 526869, 526913, 526921, 526929]
private def m20_3 : List Nat := [526981, 528385, 528421, 528513, 528521, 528529, 528549, 528641, 528649, 528677]
private def m20_4 : List Nat := [528917, 528961, 528969, 528977, 529029, 529445, 529449, 529569, 529697, 532501]
private def m20_5 : List Nat := [532517, 532545, 532549, 532553, 532613, 532741, 532773, 532801, 532805, 532809]
private def m20_6 : List Nat := [533013, 533057, 533065, 533073, 533505, 533513, 533521, 533537, 533569, 533585]
private def m20_7 : List Nat := [533633, 533637, 533649, 533761, 534533, 534593, 534597, 534601, 534661, 540709]
private def m20_8 : List Nat := [540833, 540961, 541185, 541189, 541193, 541201, 541221, 541249, 541257, 541265]
private def m20_9 : List Nat := [541321, 541329, 541857, 542753, 542881, 543009, 543237, 543249, 543361, 544801]
private def m20_10 : List Nat := [545057, 545281, 545297, 545313, 545409, 557057, 557065, 557093, 557193, 557201]
private def m20_11 : List Nat := [557313, 557329, 557349, 557573, 557605, 557633, 557641, 557649, 558113, 558117]
private def m20_12 : List Nat := [558121, 558241, 558369, 559121, 559141, 559241, 559249, 559361, 559377, 559397]
private def m20_13 : List Nat := [559621, 559653, 561153, 561161, 561169, 561189, 561281, 561425, 561685, 561729]
private def m20_14 : List Nat := [561737, 561745, 561797, 562209, 565269, 565285, 565317, 565321, 565329, 565825]
private def m20_15 : List Nat := [565833, 565841, 566273, 566281, 566289, 566305, 566337, 566353, 566401, 566405]
private def m20_16 : List Nat := [566417, 566529, 589825, 589833, 589841, 589969, 589989, 590081, 590373, 590401]
private def m20_17 : List Nat := [590409, 590417, 590881, 591873, 592001, 592389, 593921, 593937, 593957, 594049]
private def m20_18 : List Nat := [594193, 594977, 598021, 598081, 598097, 598149, 598277, 598309, 598337, 598341]
private def m20_19 : List Nat := [598345, 598549, 598661, 599041, 599049, 599057, 599073, 599105, 599121, 599169]
private def m20_20 : List Nat := [599173, 599185, 599297, 600085, 600129, 600133, 600137, 606245, 606249, 606725]
private def m20_21 : List Nat := [606737, 606849, 655365, 655381, 655433, 655493, 655621, 655653, 655681, 655685]
private def m20_22 : List Nat := [655893, 656005, 656385, 656401, 656417, 656421, 656425, 656649, 656657, 656673]
private def m20_23 : List Nat := [657413, 657429, 657473, 657477, 657481, 657541, 659461, 659521, 659525, 659529]
private def m20_24 : List Nat := [659589, 659717, 659749, 659777, 659781, 659989, 660033, 660041, 660049, 660101]
private def m20_25 : List Nat := [660485, 660553, 660609, 660613, 660625, 660737, 663617, 663633, 663685, 663813]
private def m20_26 : List Nat := [663845, 663873, 663877, 663881, 664085, 665605, 665665, 665669, 665673, 665733]
private def m20_27 : List Nat := [671745, 671761, 671777, 671781, 671785, 671809, 671825, 671873, 671881, 671889]
private def m20_28 : List Nat := [672001, 672017, 672261, 672273, 672385, 672769, 672777, 672785, 672801, 673041]
private def m20_29 : List Nat := [673793, 673797, 673809, 673857, 673861, 673865, 673921, 673925, 674049, 674065]
private def m20_30 : List Nat := [674085, 674325, 675841, 675849, 675969, 676097, 688133, 688193, 688209, 688389]
private def m20_31 : List Nat := [688405, 688457, 689153, 689157, 689217, 689221, 689225, 689281, 689285, 689297]
private def m20_32 : List Nat := [689409, 689445, 690197, 696405]
private def row20 := m20_0 ++ m20_1 ++ m20_2 ++ m20_3 ++ m20_4 ++ m20_5 ++ m20_6 ++ m20_7 ++ m20_8 ++ m20_9 ++ m20_10 ++ m20_11 ++ m20_12 ++ m20_13 ++ m20_14 ++ m20_15 ++ m20_16 ++ m20_17 ++ m20_18 ++ m20_19 ++ m20_20 ++ m20_21 ++ m20_22 ++ m20_23 ++ m20_24 ++ m20_25 ++ m20_26 ++ m20_27 ++ m20_28 ++ m20_29 ++ m20_30 ++ m20_31 ++ m20_32
private theorem hm20_0 : m20_0.all (valid 20) = true := by decide +kernel
private theorem hm20_1 : m20_1.all (valid 20) = true := by decide +kernel
private theorem hm20_2 : m20_2.all (valid 20) = true := by decide +kernel
private theorem hm20_3 : m20_3.all (valid 20) = true := by decide +kernel
private theorem hm20_4 : m20_4.all (valid 20) = true := by decide +kernel
private theorem hm20_5 : m20_5.all (valid 20) = true := by decide +kernel
private theorem hm20_6 : m20_6.all (valid 20) = true := by decide +kernel
private theorem hm20_7 : m20_7.all (valid 20) = true := by decide +kernel
private theorem hm20_8 : m20_8.all (valid 20) = true := by decide +kernel
private theorem hm20_9 : m20_9.all (valid 20) = true := by decide +kernel
private theorem hm20_10 : m20_10.all (valid 20) = true := by decide +kernel
private theorem hm20_11 : m20_11.all (valid 20) = true := by decide +kernel
private theorem hm20_12 : m20_12.all (valid 20) = true := by decide +kernel
private theorem hm20_13 : m20_13.all (valid 20) = true := by decide +kernel
private theorem hm20_14 : m20_14.all (valid 20) = true := by decide +kernel
private theorem hm20_15 : m20_15.all (valid 20) = true := by decide +kernel
private theorem hm20_16 : m20_16.all (valid 20) = true := by decide +kernel
private theorem hm20_17 : m20_17.all (valid 20) = true := by decide +kernel
private theorem hm20_18 : m20_18.all (valid 20) = true := by decide +kernel
private theorem hm20_19 : m20_19.all (valid 20) = true := by decide +kernel
private theorem hm20_20 : m20_20.all (valid 20) = true := by decide +kernel
private theorem hm20_21 : m20_21.all (valid 20) = true := by decide +kernel
private theorem hm20_22 : m20_22.all (valid 20) = true := by decide +kernel
private theorem hm20_23 : m20_23.all (valid 20) = true := by decide +kernel
private theorem hm20_24 : m20_24.all (valid 20) = true := by decide +kernel
private theorem hm20_25 : m20_25.all (valid 20) = true := by decide +kernel
private theorem hm20_26 : m20_26.all (valid 20) = true := by decide +kernel
private theorem hm20_27 : m20_27.all (valid 20) = true := by decide +kernel
private theorem hm20_28 : m20_28.all (valid 20) = true := by decide +kernel
private theorem hm20_29 : m20_29.all (valid 20) = true := by decide +kernel
private theorem hm20_30 : m20_30.all (valid 20) = true := by decide +kernel
private theorem hm20_31 : m20_31.all (valid 20) = true := by decide +kernel
private theorem hm20_32 : m20_32.all (valid 20) = true := by decide +kernel
private theorem checked20 : row20.all (valid 20) = true := by
  simp only [row20, List.all_append, hm20_0, hm20_1, hm20_2, hm20_3, hm20_4, hm20_5, hm20_6, hm20_7, hm20_8, hm20_9, hm20_10, hm20_11, hm20_12, hm20_13, hm20_14, hm20_15, hm20_16, hm20_17, hm20_18, hm20_19, hm20_20, hm20_21, hm20_22, hm20_23, hm20_24, hm20_25, hm20_26, hm20_27, hm20_28, hm20_29, hm20_30, hm20_31, hm20_32, Bool.and_self]

private def masks : Nat → List Nat
  | 1 => row1
  | 4 => row4
  | 6 => row6
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | 16 => row16
  | 17 => row17
  | 18 => row18
  | 19 => row19
  | 20 => row20
  | _ => []

private theorem checked (k : Nat) (hk : k < 21) : (masks k).all (valid k) = true := by
  match k with
  | 0 => exact rfl
  | 1 => exact checked1
  | 2 => exact rfl
  | 3 => exact rfl
  | 4 => exact checked4
  | 5 => exact rfl
  | 6 => exact checked6
  | 7 => exact rfl
  | 8 => exact checked8
  | 9 => exact checked9
  | 10 => exact checked10
  | 11 => exact checked11
  | 12 => exact checked12
  | 13 => exact checked13
  | 14 => exact checked14
  | 15 => exact checked15
  | 16 => exact checked16
  | 17 => exact checked17
  | 18 => exact checked18
  | 19 => exact checked19
  | 20 => exact checked20
  | _ + 21 => omega

private theorem certificate : (List.range 21).all (fun k =>
    ((masks k).length == T k) && inc 0 (masks k)) = true := by decide +kernel

theorem witnesses (k : Nat) (hk : k < 21) : ∃ s : List Word, s.length = T k ∧ s.Nodup ∧
    ∀ w ∈ s, w.length = k ∧ Path w ∧ Irred w ∧ Starts true w ∧ ∃ b, Ends b w := by
  have h := List.all_eq_true.mp certificate k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hs := verified k (masks k) 0 h.2 (checked k hk)
  refine ⟨(masks k).map (decode true k), (List.length_map _).trans h.1, hs.1, ?_⟩
  intro w hw
  have h := (hs.2 w hw).2
  simp only [accept, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
  refine ⟨h₁, ⟨check_sound h₆, h₅⟩, irred_of_sep h₄, h₂, ?_⟩
  cases e : w.getLast? with
  | none => simp [e] at h₃
  | some a =>
    cases a with
    | none => simp [e] at h₃
    | some b => exact ⟨b, e⟩

end Seaweed.Certificate
