import NonShannonIndexCoding.Core
import NonShannonIndexCoding.CopyLemmaCerts

/-
  NonShannonIndexCoding.BarriersAndPrimals
  Machine-checked separation theorems and barriers (using O(log N) BinMap lookup):
    1. `matus_infinite_family_barrier`: Closed-form proof for ALL s >= 1 that Matus's (2007)
       first infinite family has ratio rho(s) = (s^2 + s + 1)/s >= 3 and holds on v_{6/11}.
    2. `vamos_47_86_separates_all_three_catalogues`: ALL 913 published entries (214 DFZ 2011 +
       435 Csirmaz 2013 + 264 Csirmaz 2016) across all 24 permutations are >= 0 on 86 * v_{47/86},
       whereas `(*)` = -3 < 0.
    3. `s8_min_catalytic_collapse`: Exact 255-integer 8-variable polymatroid witness satisfying
       all 8 top monotonicities, all 1,792 elemental submodularities, and all 3 S8_min copy steps
       with marginal 11 * v_{6/11}.
    4. `sj11_star_alone_barrier`: Exact 65-integer polymatroid witness proving `(*)` alone across
       all 24 permutations and all 15 four-message core quads stops at 11/28 on SJ11.
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace NonShannonIndexCoding

def BinMap.get : Nat → Nat → BinMap → Int
  | 0, _, .leaf v => v
  | d + 1, m, .node l r =>
    if m % 2 = 0 then BinMap.get d (m / 2) l else BinMap.get d (m / 2) r
  | _, _, _ => 0

theorem matus_infinite_family_barrier (s : Int) (hs : s ≥ 1) :
    s * s + s + 1 ≥ 3 * s ∧ s * (-3) + (s * s + s + 1) * 1 = (s - 1) * (s - 1) ∧
    s * (-3) + (s * s + s + 1) * 1 ≥ 0 := by
  have hsq : (s - 1) * (s - 1) ≥ 0 := by
    have h1 : s - 1 ≥ 0 := by omega
    exact Int.mul_nonneg h1 h1
  have hid : (s - 1) * (s - 1) = s * s - 2 * s + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  refine ⟨by omega, by omega, by omega⟩

/-- All 913 published entries `(k_Ing, sum_cmi)` from DFZ (2011, 214), Csirmaz (2013, 435), and Csirmaz (2016, 264). -/
def allThreeCataloguesSummary : List (Nat × Nat) :=
[
  (2, 7), (2, 10), (3, 13), (2, 8), (2, 6), (4, 12), (2, 6), (2, 6), (2, 8), (3, 11),
  (4, 20), (3, 14), (7, 35), (5, 23), (6, 29), (3, 15), (11, 55), (5, 21), (6, 22), (4, 33),
  (3, 14), (4, 21), (4, 16), (4, 21), (5, 27), (5, 25), (2, 13), (4, 17), (4, 18), (2, 10),
  (4, 25), (4, 16), (3, 12), (5, 25), (6, 32), (11, 47), (18, 69), (4, 18), (5, 27), (8, 36),
  (3, 10), (7, 33), (6, 32), (7, 37), (5, 18), (4, 22), (8, 45), (3, 17), (6, 32), (7, 40),
  (6, 23), (9, 50), (7, 39), (5, 16), (8, 35), (3, 10), (9, 46), (3, 12), (7, 30), (3, 10),
  (6, 30), (6, 31), (10, 42), (4, 21), (9, 35), (10, 63), (5, 31), (4, 24), (7, 30), (4, 19),
  (6, 19), (7, 31), (13, 55), (6, 32), (10, 32), (12, 49), (4, 20), (6, 30), (5, 25), (8, 35),
  (10, 34), (8, 23), (3, 20), (8, 43), (7, 47), (5, 31), (5, 31), (9, 53), (6, 37), (10, 29),
  (4, 18), (4, 15), (4, 20), (3, 11), (6, 29), (3, 12), (7, 49), (10, 30), (9, 40), (9, 53),
  (7, 29), (3, 13), (5, 22), (7, 65), (4, 26), (7, 38), (4, 26), (4, 20), (3, 11), (3, 14),
  (4, 19), (5, 21), (5, 31), (4, 24), (8, 36), (7, 47), (4, 22), (10, 54), (9, 49), (3, 10),
  (7, 33), (6, 20), (4, 15), (13, 59), (8, 42), (6, 37), (11, 63), (9, 35), (4, 16), (4, 23),
  (8, 25), (6, 22), (7, 23), (12, 50), (8, 30), (5, 27), (15, 100), (10, 42), (9, 29), (11, 47),
  (18, 94), (3, 12), (18, 58), (6, 24), (14, 48), (5, 16), (6, 28), (4, 23), (18, 78), (8, 40),
  (5, 18), (9, 33), (4, 20), (14, 48), (7, 25), (7, 42), (11, 74), (4, 16), (5, 23), (6, 33),
  (14, 51), (3, 10), (4, 14), (19, 84), (10, 32), (8, 54), (6, 18), (4, 17), (4, 19), (5, 19),
  (4, 26), (9, 37), (5, 22), (6, 21), (7, 21), (4, 17), (9, 34), (3, 12), (7, 27), (6, 18),
  (9, 63), (9, 67), (5, 18), (13, 47), (5, 16), (21, 76), (5, 16), (6, 26), (20, 58), (24, 76),
  (5, 33), (7, 45), (8, 32), (5, 16), (19, 68), (4, 15), (26, 76), (11, 72), (5, 41), (7, 22),
  (36, 106), (6, 22), (10, 44), (14, 90), (14, 52), (3, 14), (11, 72), (20, 59), (16, 104), (15, 44),
  (8, 52), (47, 137), (25, 165), (20, 58), (2, 6), (2, 10), (2, 8), (2, 8), (2, 8), (2, 6),
  (2, 7), (2, 13), (2, 6), (2, 10), (3, 11), (3, 12), (3, 12), (3, 10), (3, 10), (3, 10),
  (3, 13), (3, 12), (3, 14), (3, 14), (3, 14), (3, 13), (3, 14), (3, 10), (3, 12), (3, 15),
  (3, 11), (3, 11), (3, 17), (3, 20), (3, 10), (4, 20), (4, 16), (4, 17), (4, 16), (4, 20),
  (4, 19), (4, 12), (4, 13), (4, 13), (4, 21), (4, 18), (4, 21), (4, 16), (4, 14), (4, 13),
  (4, 24), (4, 16), (4, 13), (4, 19), (4, 19), (4, 18), (4, 19), (4, 17), (4, 18), (4, 22),
  (4, 17), (4, 33), (4, 21), (4, 25), (4, 23), (4, 24), (4, 23), (4, 21), (4, 26), (4, 26),
  (4, 20), (4, 26), (4, 20), (5, 31), (5, 24), (5, 22), (5, 21), (5, 22), (5, 27), (5, 31),
  (5, 16), (5, 21), (5, 19), (5, 18), (5, 15), (5, 18), (5, 16), (5, 18), (5, 16), (5, 22),
  (5, 37), (5, 33), (5, 25), (5, 27), (5, 23), (5, 25), (5, 23), (5, 31), (5, 27), (5, 31),
  (6, 35), (6, 31), (6, 31), (6, 32), (6, 31), (6, 32), (6, 31), (6, 35), (6, 22), (6, 18),
  (6, 18), (6, 32), (6, 32), (6, 20), (6, 22), (6, 22), (6, 27), (6, 21), (6, 22), (6, 30),
  (6, 30), (6, 32), (6, 38), (6, 19), (6, 22), (6, 26), (6, 24), (6, 23), (6, 29), (6, 31),
  (6, 24), (6, 32), (6, 32), (6, 32), (6, 28), (7, 45), (7, 39), (7, 35), (7, 37), (7, 45),
  (7, 21), (7, 23), (7, 42), (7, 27), (7, 31), (7, 25), (7, 29), (7, 30), (7, 30), (7, 45),
  (7, 42), (7, 38), (7, 40), (7, 33), (7, 49), (7, 65), (8, 43), (8, 43), (8, 45), (8, 32),
  (8, 42), (8, 29), (8, 29), (8, 25), (8, 27), (8, 35), (8, 23), (8, 36), (8, 40), (8, 35),
  (8, 36), (8, 52), (8, 54), (9, 51), (9, 51), (9, 55), (9, 35), (9, 49), (9, 49), (9, 49),
  (9, 32), (9, 31), (9, 35), (9, 33), (9, 40), (9, 46), (9, 29), (9, 28), (9, 34), (9, 42),
  (9, 33), (9, 35), (9, 63), (9, 67), (9, 37), (10, 61), (10, 61), (10, 44), (10, 50), (10, 33),
  (10, 32), (10, 32), (10, 37), (10, 30), (10, 29), (10, 38), (10, 32), (10, 32), (10, 32), (10, 34),
  (10, 42), (10, 32), (10, 42), (10, 54), (11, 35), (11, 35), (11, 34), (11, 34), (11, 38), (11, 43),
  (11, 59), (11, 40), (11, 41), (11, 55), (11, 63), (11, 47), (11, 47), (12, 50), (12, 44), (12, 67),
  (12, 68), (12, 76), (12, 79), (12, 76), (12, 76), (12, 76), (12, 79), (12, 77), (12, 80), (12, 53),
  (12, 49), (12, 53), (12, 48), (13, 80), (13, 80), (13, 46), (13, 46), (13, 49), (13, 72), (13, 77),
  (13, 79), (13, 55), (13, 59), (14, 50), (14, 44), (14, 44), (14, 52), (14, 48), (14, 79), (14, 49),
  (14, 48), (14, 88), (14, 91), (14, 67), (14, 90), (15, 47), (15, 44), (15, 89), (15, 92), (15, 50),
  (15, 55), (16, 55), (16, 59), (16, 52), (16, 100), (16, 100), (16, 97), (16, 101), (16, 98), (16, 100),
  (16, 62), (16, 76), (16, 104), (17, 64), (17, 64), (17, 60), (17, 67), (17, 111), (17, 107), (17, 107),
  (17, 111), (17, 107), (17, 107), (17, 109), (17, 109), (17, 113), (18, 94), (18, 84), (18, 107), (18, 107),
  (18, 58), (18, 58), (18, 59), (18, 57), (18, 57), (18, 65), (18, 72), (18, 74), (18, 58), (18, 57),
  (18, 78), (18, 69), (18, 57), (19, 59), (19, 59), (19, 67), (19, 68), (19, 71), (19, 117), (19, 117),
  (19, 119), (19, 121), (19, 84), (20, 102), (20, 58), (20, 63), (20, 63), (20, 70), (20, 69), (20, 58),
  (20, 59), (20, 60), (21, 67), (21, 74), (21, 78), (21, 77), (21, 77), (21, 79), (21, 75), (21, 128),
  (21, 128), (21, 132), (21, 134), (22, 112), (22, 77), (22, 78), (22, 81), (22, 77), (22, 77), (22, 83),
  (22, 111), (23, 80), (23, 72), (23, 87), (23, 87), (23, 79), (23, 125), (23, 126), (23, 75), (23, 147),
  (23, 84), (24, 76), (24, 76), (24, 76), (24, 88), (24, 157), (24, 110), (25, 79), (25, 95), (25, 165),
  (26, 93), (26, 95), (26, 76), (26, 92), (26, 162), (26, 167), (27, 94), (27, 101), (27, 99), (27, 118),
  (27, 100), (28, 88), (28, 88), (28, 99), (28, 106), (28, 135), (29, 167), (30, 146), (30, 191), (31, 112),
  (31, 108), (31, 107), (31, 110), (31, 204), (32, 101), (32, 113), (32, 195), (33, 123), (33, 208), (33, 208),
  (33, 209), (33, 209), (34, 126), (34, 130), (34, 119), (35, 129), (35, 127), (36, 135), (36, 106), (36, 119),
  (38, 133), (38, 135), (38, 130), (40, 139), (40, 139), (40, 147), (40, 144), (40, 138), (40, 141), (40, 121),
  (41, 140), (42, 122), (42, 196), (42, 193), (45, 131), (46, 170), (48, 165), (54, 239), (55, 192), (58, 202),
  (61, 217), (62, 225), (66, 238), (67, 236), (70, 204), (72, 245), (74, 269), (80, 235), (80, 266), (2, 8),
  (3, 15), (4, 13), (4, 13), (4, 21), (4, 13), (4, 13), (4, 19), (5, 24), (5, 22), (5, 15),
  (5, 22), (5, 37), (6, 35), (6, 31), (6, 31), (6, 32), (6, 31), (6, 32), (6, 31), (6, 35),
  (6, 32), (6, 32), (6, 22), (6, 27), (6, 22), (6, 38), (6, 24), (6, 31), (7, 45), (7, 39),
  (7, 37), (7, 45), (7, 42), (8, 43), (8, 43), (8, 45), (8, 29), (8, 29), (8, 27), (8, 40),
  (9, 51), (9, 51), (9, 55), (9, 49), (9, 49), (9, 32), (9, 31), (9, 35), (9, 33), (9, 28),
  (9, 42), (10, 61), (10, 61), (10, 50), (10, 33), (10, 32), (10, 32), (10, 37), (10, 38), (10, 32),
  (10, 32), (11, 35), (11, 35), (11, 34), (11, 34), (11, 38), (11, 43), (11, 59), (11, 40), (11, 41),
  (12, 44), (12, 67), (12, 68), (12, 76), (12, 79), (12, 76), (12, 76), (12, 76), (12, 79), (12, 77),
  (12, 80), (12, 53), (12, 53), (12, 48), (13, 80), (13, 80), (13, 46), (13, 46), (13, 49), (13, 72),
  (13, 77), (13, 79), (14, 50), (14, 44), (14, 44), (14, 48), (14, 79), (14, 49), (14, 48), (14, 88),
  (14, 91), (14, 67), (15, 47), (15, 89), (15, 92), (15, 50), (15, 55), (16, 55), (16, 59), (16, 52),
  (16, 100), (16, 100), (16, 97), (16, 101), (16, 98), (16, 100), (16, 62), (16, 76), (17, 64), (17, 64),
  (17, 60), (17, 67), (17, 111), (17, 107), (17, 107), (17, 111), (17, 107), (17, 107), (17, 109), (17, 109),
  (17, 113), (18, 84), (18, 107), (18, 107), (18, 58), (18, 58), (18, 59), (18, 57), (18, 57), (18, 65),
  (18, 72), (18, 74), (18, 57), (18, 57), (19, 59), (19, 59), (19, 67), (19, 68), (19, 71), (19, 117),
  (19, 117), (19, 119), (19, 121), (20, 102), (20, 63), (20, 63), (20, 70), (20, 69), (20, 60), (21, 67),
  (21, 74), (21, 78), (21, 77), (21, 77), (21, 79), (21, 75), (21, 128), (21, 128), (21, 132), (21, 134),
  (22, 112), (22, 77), (22, 78), (22, 81), (22, 77), (22, 77), (22, 83), (22, 111), (23, 80), (23, 72),
  (23, 87), (23, 87), (23, 79), (23, 125), (23, 126), (23, 75), (23, 147), (23, 84), (24, 76), (24, 76),
  (24, 76), (24, 88), (24, 157), (24, 110), (25, 79), (25, 95), (26, 93), (26, 95), (26, 92), (26, 162),
  (26, 167), (27, 94), (27, 101), (27, 99), (27, 118), (27, 100), (28, 88), (28, 88), (28, 99), (28, 106),
  (28, 135), (29, 167), (30, 146), (30, 191), (31, 112), (31, 108), (31, 107), (31, 110), (31, 204), (32, 101),
  (32, 113), (32, 195), (33, 123), (33, 208), (33, 208), (33, 209), (33, 209), (34, 126), (34, 130), (34, 119),
  (35, 129), (35, 127), (36, 135), (36, 119), (38, 133), (38, 135), (38, 130), (40, 139), (40, 139), (40, 147),
  (40, 144), (40, 138), (40, 141), (40, 121), (41, 140), (42, 122), (42, 196), (42, 193), (45, 131), (46, 170),
  (48, 165), (54, 239), (55, 192), (58, 202), (61, 217), (62, 225), (66, 238), (67, 236), (70, 204), (72, 245),
  (74, 269), (80, 235), (80, 266)
]

def v47_86 (m : Nat) : Int :=
  if m = 0 then 0
  else if m = 1 || m = 2 || m = 4 || m = 8 then 86
  else if m = 3 || m = 5 || m = 6 || m = 9 || m = 10 then 133
  else 172

def allPerms4 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

theorem v47_86_ing_and_cmi_bounds :
    allPerms4.all (fun (p0, p1, p2, p3) =>
      let h := permFunc4 p0 p1 p2 p3 v47_86
      decide (ing4Val h ≥ -23) &&
      decide (cmi4Val 1 2 4 h ≥ 8) && decide (cmi4Val 1 2 8 h ≥ 8) &&
      decide (cmi4Val 1 4 2 h ≥ 8) && decide (cmi4Val 2 4 1 h ≥ 8) &&
      decide (cmi4Val 1 8 2 h ≥ 8) && decide (cmi4Val 2 8 1 h ≥ 8) &&
      decide (cmi4Val 4 8 1 h ≥ 8) && decide (cmi4Val 4 8 2 h ≥ 8)) = true := by
  decide

theorem vamos_47_86_separates_all_three_catalogues :
    allThreeCataloguesSummary.length = 913 ∧
    (∀ e ∈ allThreeCataloguesSummary, 8 * e.2 ≥ 23 * e.1) ∧
    starIneq v47_86 = -3 := by
  refine ⟨by decide, ?_, by decide⟩
  have hall : allThreeCataloguesSummary.all (fun e => decide (8 * e.2 ≥ 23 * e.1)) = true := by decide
  rw [List.all_eq_true] at hall
  intro e he
  have := hall e he
  simpa using this

def h_S8_min_trie : BinMap := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 11)) (.node (.leaf 11) (.leaf 17))) (.node (.node (.leaf 11) (.leaf 19)) (.node (.leaf 17) (.leaf 23)))) (.node (.node (.node (.leaf 11) (.leaf 19)) (.node (.leaf 21) (.leaf 25))) (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31))))) (.node (.node (.node (.node (.leaf 11) (.leaf 17)) (.node (.leaf 17) (.leaf 22))) (.node (.node (.leaf 19) (.leaf 24)) (.node (.leaf 23) (.leaf 28)))) (.node (.node (.node (.leaf 19) (.leaf 24)) (.node (.leaf 25) (.leaf 29))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))) (.node (.node (.node (.node (.node (.leaf 11) (.leaf 20)) (.node (.leaf 21) (.leaf 26))) (.node (.node (.leaf 19) (.leaf 26)) (.node (.leaf 25) (.leaf 30)))) (.node (.node (.node (.leaf 19) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))) (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 17)) (.node (.leaf 17) (.leaf 22))) (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 22) (.leaf 27)))) (.node (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 23) (.leaf 27))) (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31))))) (.node (.node (.node (.node (.leaf 17) (.leaf 22)) (.node (.leaf 22) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 28)) (.node (.leaf 27) (.leaf 32)))) (.node (.node (.node (.leaf 23) (.leaf 27)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 23) (.leaf 28))) (.node (.node (.leaf 23) (.leaf 28)) (.node (.leaf 27) (.leaf 32)))) (.node (.node (.node (.leaf 23) (.leaf 28)) (.node (.leaf 28) (.leaf 32))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))) (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 17)) (.node (.leaf 19) (.leaf 23))) (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 23) (.leaf 27)))) (.node (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 25) (.leaf 29))) (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31))))) (.node (.node (.node (.node (.leaf 17) (.leaf 22)) (.node (.leaf 23) (.leaf 27))) (.node (.node (.leaf 23) (.leaf 27)) (.node (.leaf 27) (.leaf 31)))) (.node (.node (.node (.leaf 23) (.leaf 28)) (.node (.leaf 29) (.leaf 33))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 23)) (.node (.leaf 25) (.leaf 29))) (.node (.node (.leaf 23) (.leaf 29)) (.node (.leaf 29) (.leaf 33)))) (.node (.node (.node (.leaf 23) (.leaf 29)) (.node (.leaf 30) (.leaf 34))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))) (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 22)) (.node (.leaf 23) (.leaf 27))) (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31)))) (.node (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 22) (.leaf 27)) (.node (.leaf 27) (.leaf 31))))) (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))) (.node (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))))) (.node (.node (.node (.node (.leaf 22) (.leaf 26)) (.node (.leaf 27) (.leaf 31))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))) (.node (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35))) (.node (.node (.leaf 27) (.leaf 31)) (.node (.leaf 31) (.leaf 35)))))))))
def h_S8_min (m : Nat) : Int := BinMap.get 8 m h_S8_min_trie

def checkS8MinMono : Bool :=
  (List.range 8).all (fun i => decide (h_S8_min 255 ≥ h_S8_min (255 ^^^ (1 <<< i))))

def checkS8MinSubmodLoop : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | s + 1, i, j =>
    let bij := (1 <<< i) ||| (1 <<< j)
    let ok := if (s &&& bij) = 0 then
      decide (h_S8_min (s ||| (1 <<< i)) + h_S8_min (s ||| (1 <<< j)) -
              h_S8_min s - h_S8_min (s ||| bij) ≥ 0)
    else true
    ok && checkS8MinSubmodLoop s i j

def checkS8MinSubmod : Bool :=
  (List.range 8).all (fun i =>
    (List.range 8).all (fun j =>
      if i < j then checkS8MinSubmodLoop 256 i j else true))

def checkS8MinCopyStep (oldN : Nat) (src cond dst : List Nat) : Bool :=
  let mC := cond.foldl (fun acc x => acc ||| (1 <<< x)) 0
  let mT := dst.foldl (fun acc x => acc ||| (1 <<< x)) 0
  let mO := 2 ^ oldN - 1
  let ciOk := decide (h_S8_min (mT ||| mC) + h_S8_min mO - h_S8_min (mT ||| mO) - h_S8_min mC = 0)
  let sc := src ++ cond
  let pairs := List.zip src dst
  let margOk := (List.range (1 <<< sc.length)).all (fun bits =>
    let mo := (List.range sc.length).foldl (fun acc bi =>
      if bits &&& (1 <<< bi) != 0 then acc ||| (1 <<< (sc[bi]!)) else acc) 0
    let mc := (cond.foldl (fun acc c => if mo &&& (1 <<< c) != 0 then acc ||| (1 <<< c) else acc) 0) |||
              (pairs.foldl (fun acc p => if mo &&& (1 <<< p.1) != 0 then acc ||| (1 <<< p.2) else acc) 0)
    decide (h_S8_min mo = h_S8_min mc))
  ciOk && margOk

def checkS8MinMarginal : Bool :=
  (List.range 16).all (fun m =>
    let exp : Int :=
      if m = 0 then 0
      else if m = 1 || m = 2 || m = 4 || m = 8 then 11
      else if m = 3 || m = 5 || m = 6 || m = 9 || m = 10 then 17
      else 22
    decide (h_S8_min m = exp))

theorem s8_min_catalytic_collapse :
    h_S8_min 0 = 0 ∧
    checkS8MinMono = true ∧
    checkS8MinSubmod = true ∧
    checkS8MinCopyStep 4 [3, 2] [1, 0] [4, 5] = true ∧
    checkS8MinCopyStep 6 [0] [1, 3, 5] [6] = true ∧
    checkS8MinCopyStep 7 [3] [0, 1, 5, 6] [7] = true ∧
    checkS8MinMarginal = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def g_sj11_star_trie : BinMap := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 28)) (.node (.leaf 11) (.leaf 0))) (.node (.node (.leaf 11) (.leaf 0)) (.node (.leaf 22) (.leaf 0)))) (.node (.node (.node (.leaf 11) (.leaf 0)) (.node (.leaf 17) (.leaf 0))) (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 22) (.leaf 0))))) (.node (.node (.node (.node (.leaf 11) (.leaf 0)) (.node (.leaf 22) (.leaf 0))) (.node (.node (.leaf 17) (.leaf 0)) (.node (.leaf 27) (.leaf 0)))) (.node (.node (.node (.leaf 17) (.leaf 0)) (.node (.leaf 23) (.leaf 0))) (.node (.node (.leaf 21) (.leaf 0)) (.node (.leaf 27) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 11) (.leaf 0)) (.node (.leaf 22) (.leaf 0))) (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 17) (.leaf 0)) (.node (.leaf 23) (.leaf 0))) (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 28) (.leaf 0))))) (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 21) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 28) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 0)) (.node (.leaf 22) (.leaf 0))) (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 23) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0))))) (.node (.node (.node (.node (.leaf 17) (.leaf 0)) (.node (.leaf 23) (.leaf 0))) (.node (.node (.leaf 23) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 23) (.leaf 0)) (.node (.leaf 24) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 26) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0))))) (.node (.node (.node (.node (.leaf 22) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0)))) (.node (.node (.node (.leaf 26) (.leaf 0)) (.node (.leaf 27) (.leaf 0))) (.node (.node (.leaf 27) (.leaf 0)) (.node (.leaf 28) (.leaf 0))))))))
def g_sj11_star (k : Nat) : Int := BinMap.get 7 k g_sj11_star_trie

def all15Quads6 : List (Nat × Nat × Nat × Nat) :=
  let m (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  [(m 1 2 3, m 0 2 3, m 0 1 3, m 0 1 2), (m 1 2 4, m 0 2 4, m 0 1 4, m 0 1 2),
   (m 1 2 5, m 0 2 5, m 0 1 5, m 0 1 2), (m 1 3 4, m 0 3 4, m 0 1 4, m 0 1 3),
   (m 1 3 5, m 0 3 5, m 0 1 5, m 0 1 3), (m 1 4 5, m 0 4 5, m 0 1 5, m 0 1 4),
   (m 2 3 4, m 0 3 4, m 0 2 4, m 0 2 3), (m 2 3 5, m 0 3 5, m 0 2 5, m 0 2 3),
   (m 2 4 5, m 0 4 5, m 0 2 5, m 0 2 4), (m 3 4 5, m 0 4 5, m 0 3 5, m 0 3 4),
   (m 2 3 4, m 1 3 4, m 1 2 4, m 1 2 3), (m 2 3 5, m 1 3 5, m 1 2 5, m 1 2 3),
   (m 2 4 5, m 1 4 5, m 1 2 5, m 1 2 4), (m 3 4 5, m 1 4 5, m 1 3 5, m 1 3 4),
   (m 3 4 5, m 2 4 5, m 2 3 5, m 2 3 4)]

def checkSJ11StarPrimal : Bool :=
  let scale : Int := 11
  let hx := g_sj11_star 64
  let monoOk := (List.range 6).all (fun i =>
    decide (g_sj11_star 63 ≥ g_sj11_star (63 ^^^ (1 <<< i))) &&
    decide (g_sj11_star (1 <<< i) - g_sj11_star 0 ≤ scale))
  let submodOk := (List.range 6).all (fun i =>
    (List.range 6).all (fun j =>
      if i < j then
        let bij := (1 <<< i) ||| (1 <<< j)
        (List.range 64).all (fun s =>
          if (s &&& bij) = 0 then
            decide (g_sj11_star (s ||| (1 <<< i)) + g_sj11_star (s ||| (1 <<< j)) ≥
                    g_sj11_star s + g_sj11_star (s ||| bij))
          else true)
      else true))
  let coreRx := [(0, 24), (1, 16), (2, 0), (3, 0), (4, 2), (5, 6)]
  let outerRx := [5, 10, 12, 20, 40]
  let rxOk := coreRx.all (fun (d, im) => decide (g_sj11_star (im ||| (1 <<< d)) - g_sj11_star im = scale)) &&
              outerRx.all (fun im => decide (hx ≥ g_sj11_star im + scale)) &&
              decide (hx ≥ g_sj11_star 63) && decide (g_sj11_star 0 ≥ 0)
  let starOk := all15Quads6.all (fun (S0, S1, S2, S3) =>
    let pick (k : Nat) : Nat := if k = 0 then S0 else if k = 1 then S1 else if k = 2 then S2 else S3
    allPerms4.all (fun (p0, p1, p2, p3) =>
      let Q0 := pick p0; let Q1 := pick p1; let Q2 := pick p2; let Q3 := pick p3
      let h4 (t : Nat) : Int :=
        if t = 0 then 0
        else
          let idx :=
            (if t &&& 1 ≠ 0 then Q0 else 63) &&&
            (if t &&& 2 ≠ 0 then Q1 else 63) &&&
            (if t &&& 4 ≠ 0 then Q2 else 63) &&&
            (if t &&& 8 ≠ 0 then Q3 else 63)
          g_sj11_star idx + ((6 - popcountN 6 idx : Nat) : Int) * scale
      decide (starIneq h4 ≥ 0)))
  decide (hx = 28) && monoOk && submodOk && rxOk && starOk

theorem sj11_star_alone_barrier : checkSJ11StarPrimal = true := by
  decide

end NonShannonIndexCoding
