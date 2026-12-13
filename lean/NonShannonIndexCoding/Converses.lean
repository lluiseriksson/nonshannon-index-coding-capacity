import NonShannonIndexCoding.Core
import NonShannonIndexCoding.IndexCodingBridge

/-
  NonShannonIndexCoding.Converses
  End-to-end pure-Init Lean 4.36.0 proofs of ALL SIX index-coding capacity converses
  directly from the textbook `IndexCodingCode` axioms (even for randomized encoders!):
    - SJ6-GC (CapacityAtlas Featured Open #1): C_sym <= 53/135 (via `(*)`) & C_lin <= 5/13
    - SJ11   (CapacityAtlas Featured Open #2): C_sym <= 298/759 (via `(*)` + `C163` synergy) & C_lin <= 5/13
    - SJ-Fig8 (Sun-Jafar 2015 Fig. 8):         C_sym <= 63/160 (via `(*)`) & C_lin <= 7/18
    - Symmetric Vamos Ray v_alpha:             alpha >= 29/53 (via `(*)`)
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

set_option maxRecDepth 8192

namespace NonShannonIndexCoding

/-- Extended coordinate vector on core subsets `0 .. 2^m_core - 1` plus `H(X)` at index `2^m_core`. -/
def gExtCore (m_total m_core : Nat) (u : Int) (H : Nat → Int) (k : Nat) : Int :=
  if k < 2 ^ m_core then gFunc m_total u H k else H (1 <<< m_total)

inductive IneqTag where
  | star | c163 | ing
  deriving DecidableEq

inductive ICUbKind where
  | nonneg0
  | topMono (i : Nat)
  | botInc (i : Nat)
  | submod (i j s : Nat)
  | hxCore
  | outerRx (r im : Nat)
  | ineq (tag : IneqTag) (p0 p1 p2 p3 : Nat)
  deriving DecidableEq

/-- Exact 15-coordinate vector of `(*)` (`1..15` in order). -/
def starCoeffs15 : List (Nat × Int) :=
  [(1, -10), (2, -10), (3, 15), (4, -1), (5, 8), (6, 8), (7, -10),
   (8, -3), (9, 11), (10, 11), (11, -14), (12, -5)]

/-- Exact 15-coordinate vector of `C163` (`[8; 9, 0, 9, 5, 0, 0, 0, 0]`, `1..15` in order). -/
def c163Coeffs15 : List (Nat × Int) :=
  [(1, -13), (2, -17), (3, 22), (4, -9), (5, 22), (6, 26), (7, -31),
   (9, 8), (10, 8), (11, -8), (12, -8)]

/-- Exact 15-coordinate vector of Ingleton (`1..15` in order). -/
def ingCoeffs15 : List (Nat × Int) :=
  [(1, -1), (2, -1), (3, 1), (5, 1), (6, 1), (7, -1), (9, 1), (10, 1), (11, -1), (12, -1)]

def tagCoeffs15 : IneqTag → List (Nat × Int)
  | .star => starCoeffs15
  | .c163 => c163Coeffs15
  | .ing  => ingCoeffs15

/-- Expand a permuted 4-variable inequality on 4-tuple `(S0, S1, S2, S3)` into `(g-mask, coeff)` terms. -/
def expandIneq4 (m_core S0 S1 S2 S3 : Nat) (tag : IneqTag) (p0 p1 p2 p3 : Nat) (w : Int) : List (Nat × Int) :=
  let full := 2 ^ m_core - 1
  let pick (k : Nat) : Nat :=
    if k = 0 then S0 else if k = 1 then S1 else if k = 2 then S2 else S3
  let Q0 := pick p0; let Q1 := pick p1; let Q2 := pick p2; let Q3 := pick p3
  (tagCoeffs15 tag).map (fun (t, c) => (inter4 full Q0 Q1 Q2 Q3 t, w * c))

def ineq4Rhs (m_core S0 S1 S2 S3 : Nat) (tag : IneqTag) (p0 p1 p2 p3 : Nat) : Int :=
  let full := 2 ^ m_core - 1
  let pick (k : Nat) : Nat :=
    if k = 0 then S0 else if k = 1 then S1 else if k = 2 then S2 else S3
  let Q0 := pick p0; let Q1 := pick p1; let Q2 := pick p2; let Q3 := pick p3
  (tagCoeffs15 tag).foldl (fun acc (t, c) =>
    let idx := inter4 full Q0 Q1 Q2 Q3 t
    acc - c * ((m_core - popcountN m_core idx : Nat) : Int)) 0

/-- Expand a list of weighted `ICUbKind` inequalities into raw `(gExtCore-idx, coeff)` terms. -/
def expandICUb (m_core S0 S1 S2 S3 : Nat) : List (ICUbKind × Int) → List (Nat × Int)
  | [] => []
  | (kind, w) :: rest =>
    let full := 2 ^ m_core - 1
    let hx := 2 ^ m_core
    let head : List (Nat × Int) :=
      match kind with
      | .nonneg0 => [(0, w)]
      | .topMono i => [(full, w), (full ^^^ (1 <<< i), -w)]
      | .botInc i => [(0, w), (1 <<< i, -w)]
      | .submod i j s => [(s ||| (1 <<< i), w), (s ||| (1 <<< j), w), (s, -w), (s ||| (1 <<< i) ||| (1 <<< j), -w)]
      | .hxCore => [(hx, w), (full, -w)]
      | .outerRx _ im => [(hx, w), (im, -w)]
      | .ineq tag p0 p1 p2 p3 => expandIneq4 m_core S0 S1 S2 S3 tag p0 p1 p2 p3 w
    head ++ expandICUb m_core S0 S1 S2 S3 rest

def sumICUbRhs (m_core S0 S1 S2 S3 : Nat) : List (ICUbKind × Int) → Int
  | [] => 0
  | (kind, w) :: rest =>
    let r : Int :=
      match kind with
      | .nonneg0 => 0
      | .topMono _ => 0
      | .botInc _ => -1
      | .submod _ _ _ => 0
      | .hxCore => 0
      | .outerRx _ _ => 1
      | .ineq tag p0 p1 p2 p3 => ineq4Rhs m_core S0 S1 S2 S3 tag p0 p1 p2 p3
    w * r + sumICUbRhs m_core S0 S1 S2 S3 rest

def expandICEq : List (Nat × Nat × Int) → List (Nat × Int)
  | [] => []
  | (d, im, w) :: rest => (im ||| (1 <<< d), w) :: (im, -w) :: expandICEq rest

def sumICEqRhs : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_, _, w) :: rest => w + sumICEqRhs rest

/-! ### Soundness of Each Axiom Kind Directly from `IndexCodingCode` -/

theorem popcountN_le (m S : Nat) : popcountN m S ≤ m := by
  induction m generalizing S with
  | zero => simp [popcountN]
  | succ m ih =>
    simp only [popcountN]
    have := ih (S >>> 1)
    split <;> omega

theorem popcountN_comp_eq (m S : Nat) (hS : S < 2 ^ m) :
    popcountN m (compMask m S) = m - popcountN m S := by
  have hdisj : (S &&& compMask m S) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_and, Nat.testBit_xor]
    by_cases hk : k < m
    · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
    · have hSk : S.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hSk]
  have hor : S ||| compMask m S = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_or, Nat.testBit_xor]
    by_cases hk : k < m
    · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
    · have hSk : S.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) (by omega)))
      have hFk : (2 ^ m - 1).testBit k = false := by rw [Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [hSk, hFk]
  have hpop_full : ∀ k : Nat, popcountN k (2 ^ k - 1) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlsb : ((2 ^ (k + 1) - 1) &&& 1) = 1 := by
        rw [Nat.and_one_is_mod, Nat.pow_succ]
        have : 2 ^ k ≥ 1 := Nat.one_le_two_pow
        omega
      have hsr : (2 ^ (k + 1) - 1) >>> 1 = 2 ^ k - 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_succ]
        have : 2 ^ k ≥ 1 := Nat.one_le_two_pow
        omega
      simp only [popcountN, hlsb, hsr, ite_true, ih]
      omega
  have hu := popcountN_union_inter m S (compMask m S)
  rw [hor, hdisj, popcountN_zero, hpop_full m] at hu
  omega

theorem popcountN_widen (m_core m_total S : Nat) (hle : m_core ≤ m_total) (hS : S < 2 ^ m_core) :
    popcountN m_total S = popcountN m_core S := by
  induction m_total generalizing m_core S with
  | zero =>
    have : m_core = 0 := by omega
    subst this; rfl
  | succ mt ih =>
    cases m_core with
    | zero =>
      have : S = 0 := by omega
      subst this; rw [popcountN_zero]; rfl
    | succ mc =>
      have hS2 : S >>> 1 < 2 ^ mc := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        have : 2 ^ (mc + 1) = 2 ^ mc * 2 := Nat.pow_succ 2 mc
        omega
      simp only [popcountN]
      rw [ih mc (S >>> 1) (by omega) hS2]

theorem inter4_lt_core (m_core S0 S1 S2 S3 t : Nat) (h0 : S0 < 2 ^ m_core) :
    inter4 (2 ^ m_core - 1) S0 S1 S2 S3 t < 2 ^ m_core := by
  unfold inter4
  have hF : 2 ^ m_core - 1 < 2 ^ m_core := by have : 2 ^ m_core ≥ 1 := Nat.one_le_two_pow; omega
  have ha : (if t &&& 1 ≠ 0 then S0 else 2 ^ m_core - 1) < 2 ^ m_core := by split <;> assumption
  exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left ha))

theorem inter4_widen_eq (m_core m_total S0 S1 S2 S3 t : Nat) (hle : m_core ≤ m_total)
    (h0 : S0 < 2 ^ m_core) (h1 : S1 < 2 ^ m_core) (h2 : S2 < 2 ^ m_core) (h3 : S3 < 2 ^ m_core)
    (ht1 : 1 ≤ t) (ht15 : t ≤ 15) :
    inter4 (2 ^ m_total - 1) S0 S1 S2 S3 t = inter4 (2 ^ m_core - 1) S0 S1 S2 S3 t := by
  unfold inter4
  have hpow : 2 ^ m_core ≤ 2 ^ m_total := Nat.pow_le_pow_right (by decide) hle
  have hF1 : (2 ^ m_total - 1) &&& S1 = S1 := and_full_eq m_total S1 (Nat.lt_of_lt_of_le h1 hpow)
  have hF2 : (2 ^ m_total - 1) &&& S2 = S2 := and_full_eq m_total S2 (Nat.lt_of_lt_of_le h2 hpow)
  have hF3 : (2 ^ m_total - 1) &&& S3 = S3 := and_full_eq m_total S3 (Nat.lt_of_lt_of_le h3 hpow)
  have hc1 : (2 ^ m_core - 1) &&& S1 = S1 := and_full_eq m_core S1 h1
  have hc2 : (2 ^ m_core - 1) &&& S2 = S2 := and_full_eq m_core S2 h2
  have hc3 : (2 ^ m_core - 1) &&& S3 = S3 := and_full_eq m_core S3 h3
  have h01 : S0 &&& S1 < 2 ^ m_core := Nat.lt_of_le_of_lt Nat.and_le_left h0
  have h02 : S0 &&& S2 < 2 ^ m_core := Nat.lt_of_le_of_lt Nat.and_le_left h0
  have h12 : S1 &&& S2 < 2 ^ m_core := Nat.lt_of_le_of_lt Nat.and_le_left h1
  have h012 : S0 &&& S1 &&& S2 < 2 ^ m_core := Nat.lt_of_le_of_lt Nat.and_le_left h01
  have hFt : ∀ X, X < 2 ^ m_core → X &&& (2 ^ m_total - 1) = X := fun X hX => by
    rw [Nat.and_comm]; exact and_full_eq m_total X (Nat.lt_of_lt_of_le hX hpow)
  have hCt : ∀ X, X < 2 ^ m_core → X &&& (2 ^ m_core - 1) = X := fun X hX => by
    rw [Nat.and_comm]; exact and_full_eq m_core X hX
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
                  t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change S0 &&& (2^m_total - 1) &&& (2^m_total - 1) &&& (2^m_total - 1) = S0 &&& (2^m_core - 1) &&& (2^m_core - 1) &&& (2^m_core - 1)
    rw [hFt S0 h0, hFt S0 h0, hFt S0 h0, hCt S0 h0, hCt S0 h0, hCt S0 h0]
  · change (2^m_total - 1) &&& S1 &&& (2^m_total - 1) &&& (2^m_total - 1) = (2^m_core - 1) &&& S1 &&& (2^m_core - 1) &&& (2^m_core - 1)
    rw [hF1, hFt S1 h1, hFt S1 h1, hc1, hCt S1 h1, hCt S1 h1]
  · change S0 &&& S1 &&& (2^m_total - 1) &&& (2^m_total - 1) = S0 &&& S1 &&& (2^m_core - 1) &&& (2^m_core - 1)
    rw [hFt _ h01, hFt _ h01, hCt _ h01, hCt _ h01]
  · change (2^m_total - 1) &&& (2^m_total - 1) &&& S2 &&& (2^m_total - 1) = (2^m_core - 1) &&& (2^m_core - 1) &&& S2 &&& (2^m_core - 1)
    rw [Nat.and_self, hF2, hFt S2 h2, Nat.and_self, hc2, hCt S2 h2]
  · change S0 &&& (2^m_total - 1) &&& S2 &&& (2^m_total - 1) = S0 &&& (2^m_core - 1) &&& S2 &&& (2^m_core - 1)
    rw [hFt S0 h0, hFt _ h02, hCt S0 h0, hCt _ h02]
  · change (2^m_total - 1) &&& S1 &&& S2 &&& (2^m_total - 1) = (2^m_core - 1) &&& S1 &&& S2 &&& (2^m_core - 1)
    rw [hF1, hFt _ h12, hc1, hCt _ h12]
  · change S0 &&& S1 &&& S2 &&& (2^m_total - 1) = S0 &&& S1 &&& S2 &&& (2^m_core - 1)
    rw [hFt _ h012, hCt _ h012]
  · change (2^m_total - 1) &&& (2^m_total - 1) &&& (2^m_total - 1) &&& S3 = (2^m_core - 1) &&& (2^m_core - 1) &&& (2^m_core - 1) &&& S3
    rw [Nat.and_self, Nat.and_self, hF3, Nat.and_self, Nat.and_self, hc3]
  · change S0 &&& (2^m_total - 1) &&& (2^m_total - 1) &&& S3 = S0 &&& (2^m_core - 1) &&& (2^m_core - 1) &&& S3
    rw [hFt S0 h0, hFt S0 h0, hCt S0 h0, hCt S0 h0]
  · change (2^m_total - 1) &&& S1 &&& (2^m_total - 1) &&& S3 = (2^m_core - 1) &&& S1 &&& (2^m_core - 1) &&& S3
    rw [hF1, hFt S1 h1, hc1, hCt S1 h1]
  · change S0 &&& S1 &&& (2^m_total - 1) &&& S3 = S0 &&& S1 &&& (2^m_core - 1) &&& S3
    rw [hFt _ h01, hCt _ h01]
  · change (2^m_total - 1) &&& (2^m_total - 1) &&& S2 &&& S3 = (2^m_core - 1) &&& (2^m_core - 1) &&& S2 &&& S3
    rw [Nat.and_self, hF2, Nat.and_self, hc2]
  · change S0 &&& (2^m_total - 1) &&& S2 &&& S3 = S0 &&& (2^m_core - 1) &&& S2 &&& S3
    rw [hFt S0 h0, hCt S0 h0]
  · change (2^m_total - 1) &&& S1 &&& S2 &&& S3 = (2^m_core - 1) &&& S1 &&& S2 &&& S3
    rw [hF1, hc1]
  · rfl

/-- Evaluate a single 4-variable inequality on `(Q0, Q1, Q2, Q3) < 2^m_core` inside `m_total ≥ m_core`. -/
theorem eval_tag_on_core {m_total m_core : Nat} (hle : m_core ≤ m_total)
    (u : Int) (H : Nat → Int) (h0 : H 0 = 0)
    (Q0 Q1 Q2 Q3 : Nat) (hq0 : Q0 < 2 ^ m_core) (hq1 : Q1 < 2 ^ m_core) (hq2 : Q2 < 2 ^ m_core) (hq3 : Q3 < 2 ^ m_core)
    (tag : IneqTag)
    (hvalid :
      match tag with
      | .star => starIneq (marginal4 (withX m_total (compMask m_total Q0)) (withX m_total (compMask m_total Q1))
                                     (withX m_total (compMask m_total Q2)) (withX m_total (compMask m_total Q3)) H) ≥ 0
      | .c163 => c163Ineq (marginal4 (withX m_total (compMask m_total Q0)) (withX m_total (compMask m_total Q1))
                                     (withX m_total (compMask m_total Q2)) (withX m_total (compMask m_total Q3)) H) ≥ 0
      | .ing  => ing4Val  (marginal4 (withX m_total (compMask m_total Q0)) (withX m_total (compMask m_total Q1))
                                     (withX m_total (compMask m_total Q2)) (withX m_total (compMask m_total Q3)) H) ≥ 0) :
    evalLin ((tagCoeffs15 tag).map (fun (t, c) => (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t, c)))
      (gExtCore m_total m_core u H) ≥
    ((tagCoeffs15 tag).foldl (fun acc (t, c) =>
      let idx := inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t
      acc - c * ((m_core - popcountN m_core idx : Nat) : Int)) 0) * u := by
  have hpow : 2 ^ m_core ≤ 2 ^ m_total := Nat.pow_le_pow_right (by decide) hle
  let Y0 := withX m_total (compMask m_total Q0)
  let Y1 := withX m_total (compMask m_total Q1)
  let Y2 := withX m_total (compMask m_total Q2)
  let Y3 := withX m_total (compMask m_total Q3)
  have hm0 : marginal4 Y0 Y1 Y2 Y3 H 0 = 0 := by simp [marginal4, h0]
  have hterm : ∀ t : Nat, 1 ≤ t → t ≤ 15 →
      marginal4 Y0 Y1 Y2 Y3 H t =
        gExtCore m_total m_core u H (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) +
        ((m_core - popcountN m_core (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) : Nat) : Int) * u +
        ((m_total - m_core : Nat) : Int) * u := by
    intro t ht1 ht15
    have hmeq := marginal4_eq_gFunc u H Q0 Q1 Q2 Q3
      (Nat.lt_of_lt_of_le hq0 hpow) (Nat.lt_of_lt_of_le hq1 hpow)
      (Nat.lt_of_lt_of_le hq2 hpow) (Nat.lt_of_lt_of_le hq3 hpow) t ht1 ht15
    have hidx_lt := inter4_lt_core m_core Q0 Q1 Q2 Q3 t hq0
    have hwid := inter4_widen_eq m_core m_total Q0 Q1 Q2 Q3 t hle hq0 hq1 hq2 hq3 ht1 ht15
    have hgext : gExtCore m_total m_core u H (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) =
                 gFunc m_total u H (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) := by
      simp [gExtCore, hidx_lt]
    have hpop1 := popcountN_comp_eq m_total (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) (Nat.lt_of_lt_of_le hidx_lt hpow)
    have hpop2 := popcountN_widen m_core m_total (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) hle hidx_lt
    have hpop_le : popcountN m_core (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) ≤ m_core :=
      popcountN_le m_core _
    have hsplit : ((m_total - popcountN m_core (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) : Nat) : Int) =
                  ((m_core - popcountN m_core (inter4 (2 ^ m_core - 1) Q0 Q1 Q2 Q3 t) : Nat) : Int) +
                  ((m_total - m_core : Nat) : Int) := by
      omega
    change marginal4 Y0 Y1 Y2 Y3 H t = _
    rw [hmeq, hwid, ← hgext, hpop1, hpop2, hsplit, Int.add_mul]
    omega
  have h1 := hterm 1 (by decide) (by decide)
  have h2 := hterm 2 (by decide) (by decide)
  have h3 := hterm 3 (by decide) (by decide)
  have h4' := hterm 4 (by decide) (by decide)
  have h5 := hterm 5 (by decide) (by decide)
  have h6 := hterm 6 (by decide) (by decide)
  have h7 := hterm 7 (by decide) (by decide)
  have h8 := hterm 8 (by decide) (by decide)
  have h9 := hterm 9 (by decide) (by decide)
  have h10 := hterm 10 (by decide) (by decide)
  have h11 := hterm 11 (by decide) (by decide)
  have h12 := hterm 12 (by decide) (by decide)
  cases tag
  · dsimp only [tagCoeffs15, starCoeffs15, List.map, List.foldl, evalLin] at *
    dsimp [starIneq, ing4Val, cmi4Val] at hvalid
    change _ ≥ 0 at hvalid
    rw [hm0, h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11, h12] at hvalid
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.zero_sub, Int.mul_assoc] at hvalid ⊢
    omega
  · dsimp only [tagCoeffs15, c163Coeffs15, List.map, List.foldl, evalLin] at *
    dsimp [c163Ineq, ing4Val, cmi4Val] at hvalid
    change _ ≥ 0 at hvalid
    rw [hm0, h1, h2, h3, h4', h5, h6, h7, h9, h10, h11, h12] at hvalid
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.zero_sub, Int.mul_assoc] at hvalid ⊢
    omega
  · dsimp only [tagCoeffs15, ingCoeffs15, List.map, List.foldl, evalLin] at *
    dsimp [ing4Val, cmi4Val] at hvalid
    change _ ≥ 0 at hvalid
    rw [hm0, h1, h2, h3, h5, h6, h7, h9, h10, h11, h12] at hvalid
    simp only [Int.sub_mul, Int.neg_mul, Int.zero_sub, Int.mul_assoc] at hvalid ⊢
    omega

theorem evalLin_scale_map (w : Int) (ts : List (Nat × Int)) (f : Nat → Int) :
    evalLin (ts.map (fun (k, c) => (k, w * c))) f = w * evalLin ts f := by
  induction ts with
  | nil => simp [evalLin]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.map, evalLin, ih, Int.mul_add, Int.mul_assoc]

def validICUbList (m_total m_core : Nat) (rx : List (Nat × Nat))
    (hasStar hasC163 hasIng : Bool) : List (ICUbKind × Int) → Bool
  | [] => true
  | (kind, w) :: rest =>
    let ok := decide (m_core ≤ m_total) && decide (w ≥ 0) &&
      match kind with
      | .nonneg0 => true
      | .topMono i => decide (i < m_core)
      | .botInc i => decide (i < m_core)
      | .submod i j s =>
        decide (i < j) && decide (j < m_core) && decide (s < 2 ^ m_core) &&
        decide ((s &&& ((1 <<< i) ||| (1 <<< j))) = 0)
      | .hxCore => true
      | .outerRx r im =>
        decide (r < m_total) && decide (im < 2 ^ m_core) &&
        decide ((im &&& (1 <<< r)) = 0) && decide ((r, im) ∈ rx)
      | .ineq tag p0 p1 p2 p3 =>
        decide (p0 < 4) && decide (p1 < 4) && decide (p2 < 4) && decide (p3 < 4) &&
        match tag with
        | .star => hasStar
        | .c163 => hasC163
        | .ing  => hasIng
    ok && validICUbList m_total m_core rx hasStar hasC163 hasIng rest

def validICEqList (m_core : Nat) (rx : List (Nat × Nat)) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (d, im, _) :: rest =>
    decide (d < m_core) && decide (im < 2 ^ m_core) &&
    decide ((im &&& (1 <<< d)) = 0) && decide ((d, im) ∈ rx) &&
    validICEqList m_core rx rest

theorem evalICUb_ge (m_total m_core : Nat) (rx : List (Nat × Nat)) (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode m_total rx u H)
    (S0 S1 S2 S3 : Nat) (h0 : S0 < 2 ^ m_core) (h1 : S1 < 2 ^ m_core) (h2 : S2 < 2 ^ m_core) (h3 : S3 < 2 ^ m_core)
    (hasStar hasC163 hasIng : Bool)
    (hStar : hasStar = true → SatisfiesStar H)
    (hC163 : hasC163 = true → SatisfiesC163 H)
    (hIng  : hasIng  = true → SatisfiesIngleton H)
    (ts : List (ICUbKind × Int))
    (hv : validICUbList m_total m_core rx hasStar hasC163 hasIng ts = true) :
    evalLin (expandICUb m_core S0 S1 S2 S3 ts) (gExtCore m_total m_core u H) ≥
      sumICUbRhs m_core S0 S1 S2 S3 ts * u := by
  induction ts with
  | nil => simp [expandICUb, sumICUbRhs, evalLin]
  | cons p rest ih =>
    rcases p with ⟨kind, w⟩
    simp only [validICUbList, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hle, hw⟩, hkind⟩, hrest⟩
    have htail := ih hrest
    have hpow : 2 ^ m_core ≤ 2 ^ m_total := Nat.pow_le_pow_right (by decide) hle
    have hpos_pow : 2 ^ m_core ≥ 1 := Nat.one_le_two_pow
    have hfull_lt : 2 ^ m_core - 1 < 2 ^ m_core := by omega
    simp only [expandICUb, sumICUbRhs, evalLin_append, Int.add_mul]
    have hhead :
        evalLin (match kind with
          | .nonneg0 => [(0, w)]
          | .topMono i => [(2 ^ m_core - 1, w), ((2 ^ m_core - 1) ^^^ (1 <<< i), -w)]
          | .botInc i => [(0, w), (1 <<< i, -w)]
          | .submod i j s => [(s ||| (1 <<< i), w), (s ||| (1 <<< j), w), (s, -w), (s ||| (1 <<< i) ||| (1 <<< j), -w)]
          | .hxCore => [(2 ^ m_core, w), (2 ^ m_core - 1, -w)]
          | .outerRx _ im => [(2 ^ m_core, w), (im, -w)]
          | .ineq tag p0 p1 p2 p3 => expandIneq4 m_core S0 S1 S2 S3 tag p0 p1 p2 p3 w)
          (gExtCore m_total m_core u H) ≥
        (w * match kind with
          | .nonneg0 => 0
          | .topMono _ => 0
          | .botInc _ => -1
          | .submod _ _ _ => 0
          | .hxCore => 0
          | .outerRx _ _ => 1
          | .ineq tag p0 p1 p2 p3 => ineq4Rhs m_core S0 S1 S2 S3 tag p0 p1 p2 p3) * u := by
      cases kind with
      | nonneg0 =>
        simp only [evalLin, gExtCore, Nat.lt_of_lt_of_le (Nat.zero_lt_one) hpos_pow, ite_true]
        have hg0 := gFunc_zero_nonneg hc
        have := Int.mul_nonneg hw hg0
        omega
      | topMono i =>
        simp only [decide_eq_true_eq] at hkind
        have hbit : 1 <<< i < 2 ^ m_core := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hkind
        have hxi : (2 ^ m_core - 1) ^^^ (1 <<< i) < 2 ^ m_core := Nat.xor_lt_two_pow hfull_lt hbit
        have hsub : (((2 ^ m_core - 1) ^^^ (1 <<< i)) &&& (2 ^ m_core - 1)) = (2 ^ m_core - 1) ^^^ (1 <<< i) := by
          rw [Nat.and_comm]; exact and_full_eq m_core _ hxi
        have hm := gFunc_mono hc _ _ (Nat.lt_of_lt_of_le hxi hpow) (Nat.lt_of_lt_of_le hfull_lt hpow) hsub
        simp only [evalLin, gExtCore, hfull_lt, hxi, ite_true]
        have h1 : w * (gFunc m_total u H (2 ^ m_core - 1) - gFunc m_total u H ((2 ^ m_core - 1) ^^^ (1 <<< i))) ≥ 0 :=
          Int.mul_nonneg hw (by omega)
        rw [Int.mul_sub] at h1; rw [Int.neg_mul]; omega
      | botInc i =>
        simp only [decide_eq_true_eq] at hkind
        have hbit : 1 <<< i < 2 ^ m_core := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hkind
        have hb := gFunc_bot_inc hc i (Nat.lt_of_lt_of_le hkind hle)
        simp only [evalLin, gExtCore, Nat.lt_of_lt_of_le Nat.zero_lt_one hpos_pow, hbit, ite_true]
        have h1 : w * (gFunc m_total u H 0 - gFunc m_total u H (1 <<< i) + u) ≥ 0 :=
          Int.mul_nonneg hw (by omega)
        rw [Int.mul_add, Int.mul_sub] at h1; simp only [Int.mul_neg, Int.mul_one, Int.neg_mul] at *; omega
      | submod i j s =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkind
        rcases hkind with ⟨⟨⟨hij, hjm⟩, hsm⟩, hdisj⟩
        have hbi : 1 <<< i < 2 ^ m_core := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have hbj : 1 <<< j < 2 ^ m_core := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hjm
        have hsi : s ||| (1 <<< i) < 2 ^ m_core := Nat.or_lt_two_pow hsm hbi
        have hsj : s ||| (1 <<< j) < 2 ^ m_core := Nat.or_lt_two_pow hsm hbj
        have hsij : s ||| (1 <<< i) ||| (1 <<< j) < 2 ^ m_core := Nat.or_lt_two_pow hsi hbj
        have hsm' := gFunc_submod hc (s ||| (1 <<< i)) (s ||| (1 <<< j))
          (Nat.lt_of_lt_of_le hsi hpow) (Nat.lt_of_lt_of_le hsj hpow)
        have hor_eq : (s ||| (1 <<< i)) ||| (s ||| (1 <<< j)) = s ||| (1 <<< i) ||| (1 <<< j) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
          cases s.testBit k <;> cases (1 <<< i).testBit k <;> cases (1 <<< j).testBit k <;> rfl
        have hand_eq : (s ||| (1 <<< i)) &&& (s ||| (1 <<< j)) = s := by
          apply Nat.eq_of_testBit_eq; intro k
          have hd := congrArg (fun x => x.testBit k) hdisj
          rw [Nat.testBit_and, Nat.testBit_or, testBit_one_shl, testBit_one_shl] at hd
          rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, testBit_one_shl, testBit_one_shl]
          have hne : i ≠ j := by omega
          by_cases hki : k = i
          · subst hki; simp [hne] at hd ⊢
          · by_cases hkj : k = j
            · subst hkj; simp [hki] at hd ⊢
            · simp [hki, hkj]
        rw [hor_eq, hand_eq] at hsm'
        simp only [evalLin, gExtCore, hsm, hsi, hsj, hsij, ite_true]
        have h1 : w * (gFunc m_total u H (s ||| (1 <<< i)) + gFunc m_total u H (s ||| (1 <<< j)) -
                       gFunc m_total u H s - gFunc m_total u H (s ||| (1 <<< i) ||| (1 <<< j))) ≥ 0 :=
          Int.mul_nonneg hw hsm'
        simp only [Int.mul_add, Int.mul_sub, Int.neg_mul] at h1 ⊢; omega
      | hxCore =>
        have hle' := gFunc_le_HX hc (2 ^ m_core - 1) (Nat.lt_of_lt_of_le hfull_lt hpow)
        simp only [evalLin, gExtCore, Nat.lt_irrefl, hfull_lt, ite_false, ite_true]
        have h1 : w * (H (1 <<< m_total) - gFunc m_total u H (2 ^ m_core - 1)) ≥ 0 := Int.mul_nonneg hw hle'
        rw [Int.mul_sub] at h1; rw [Int.neg_mul]; omega
      | outerRx r im =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkind
        rcases hkind with ⟨⟨⟨hr, him⟩, hdisj⟩, hmem⟩
        have ho := gFunc_outer_rx hc r im hmem hr (Nat.lt_of_lt_of_le him hpow) hdisj
        simp only [evalLin, gExtCore, Nat.lt_irrefl, him, ite_false, ite_true]
        have h1 : w * (H (1 <<< m_total) - gFunc m_total u H im - u) ≥ 0 := Int.mul_nonneg hw (by omega)
        simp only [Int.mul_sub, Int.neg_mul, Int.mul_one] at h1 ⊢; omega
      | ineq tag p0 p1 p2 p3 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkind
        rcases hkind with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, htag⟩
        let pick (k : Nat) : Nat := if k = 0 then S0 else if k = 1 then S1 else if k = 2 then S2 else S3
        have hpick : ∀ k, pick k < 2 ^ m_core := fun k => by
          dsimp only [pick]; split; exact h0; split; exact h1; split; exact h2; exact h3
        have hev := eval_tag_on_core hle u H hc.H_zero (pick p0) (pick p1) (pick p2) (pick p3)
          (hpick p0) (hpick p1) (hpick p2) (hpick p3) tag (by
            cases tag
            · exact hStar htag _ _ _ _
            · exact hC163 htag _ _ _ _
            · exact hIng  htag _ _ _ _)
        unfold expandIneq4 ineq4Rhs
        dsimp only
        have hmap_eq :
            ((tagCoeffs15 tag).map (fun (t, c) => (inter4 (2 ^ m_core - 1) (pick p0) (pick p1) (pick p2) (pick p3) t, w * c))) =
            (((tagCoeffs15 tag).map (fun (t, c) => (inter4 (2 ^ m_core - 1) (pick p0) (pick p1) (pick p2) (pick p3) t, c))).map (fun (k, c) => (k, w * c))) := by
          rw [List.map_map]; rfl
        have hdiff : evalLin ((tagCoeffs15 tag).map (fun (t, c) => (inter4 (2 ^ m_core - 1) (pick p0) (pick p1) (pick p2) (pick p3) t, c)))
                       (gExtCore m_total m_core u H) -
                     ((tagCoeffs15 tag).foldl (fun acc (t, c) =>
                       let idx := inter4 (2 ^ m_core - 1) (pick p0) (pick p1) (pick p2) (pick p3) t
                       acc - c * ((m_core - popcountN m_core idx : Nat) : Int)) 0) * u ≥ 0 := by
          omega
        have hmul := Int.mul_nonneg hw hdiff
        rw [Int.mul_sub, ← Int.mul_assoc] at hmul
        change evalLin ((tagCoeffs15 tag).map (fun (t, c) => (inter4 (2 ^ m_core - 1) (pick p0) (pick p1) (pick p2) (pick p3) t, w * c)))
          (gExtCore m_total m_core u H) ≥ _
        rw [hmap_eq, evalLin_scale_map]
        exact Int.le_of_sub_nonneg hmul
    cases kind <;> exact Int.add_le_add hhead htail

theorem evalICEq_eq (m_total m_core : Nat) (rx : List (Nat × Nat)) (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode m_total rx u H) (hle : m_core ≤ m_total := by decide)
    (ts : List (Nat × Nat × Int)) (hv : validICEqList m_core rx ts = true) :
    evalLin (expandICEq ts) (gExtCore m_total m_core u H) = sumICEqRhs ts * u := by
  induction ts with
  | nil => simp [expandICEq, sumICEqRhs, evalLin]
  | cons p rest ih =>
    rcases p with ⟨d, im, w⟩
    simp only [validICEqList, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨hd, him⟩, hdisj⟩, hmem⟩, hrest⟩
    have htail := ih hrest
    have hpow : 2 ^ m_core ≤ 2 ^ m_total := Nat.pow_le_pow_right (by decide) hle
    have hbit : 1 <<< d < 2 ^ m_core := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hd
    have hdim : im ||| (1 <<< d) < 2 ^ m_core := Nat.or_lt_two_pow him hbit
    have hdec := gFunc_decode hc d im hmem (Nat.lt_of_lt_of_le hd hle) (Nat.lt_of_lt_of_le him hpow) hdisj
    simp only [expandICEq, sumICEqRhs, evalLin, gExtCore, hdim, him, ite_true, Int.add_mul]
    have hlin : w * gFunc m_total u H (im ||| (1 <<< d)) + (-w) * gFunc m_total u H im = w * u := by
      calc
        w * gFunc m_total u H (im ||| (1 <<< d)) + (-w) * gFunc m_total u H im
            = w * (gFunc m_total u H (im ||| (1 <<< d)) - gFunc m_total u H im) := by
              simp only [Int.mul_sub, Int.neg_mul]; omega
        _ = w * u := by rw [hdec]
    omega

/-! ### Exact Instance Definitions (matching Sun-Jafar 2015 & CapacityAtlas) -/

/-- SJ6-GC (Sun-Jafar 6-message, 10-receiver groupcast; CapacityAtlas featured open problem). -/
def SJ6_GC_RX : List (Nat × Nat) := [(0, 10), (0, 24), (1, 16), (2, 0), (3, 0), (4, 2), (5, 5), (5, 6), (5, 12), (5, 20)]

/-- SJ11 (Sun-Jafar 11-message multiple unicast; CapacityAtlas featured open problem). -/
def SJ11_RX : List (Nat × Nat) := [(0, 24), (1, 16), (2, 0), (3, 0), (4, 2), (5, 6), (6, 5), (7, 10), (8, 12), (9, 20), (10, 40)]

/-- SJ-Fig8 (Sun-Jafar 2015 Fig. 8, 12-message multiple unicast with 8 alignment edges). -/
def SJ_FIG8_RX : List (Nat × Nat) := [(0, 12), (1, 48), (2, 0), (3, 0), (4, 3), (5, 12), (6, 4), (7, 6), (8, 10), (9, 20), (10, 24), (11, 72)]

/-! ### Symmetric Vamos Ray Corollary (`alpha >= 29/53`) -/

/-- Canonical 1-parameter symmetric Vamos ray `q * v_{p/q}`:
    singletons = `q`, 5 circuit pairs = `q + p`, non-circuit pair `(C, D)` = `2q`, triples & quad = `2q`. -/
def vamosRayScaled (p q : Int) (m : Nat) : Int :=
  if m = 0 then 0
  else if m = 1 || m = 2 || m = 4 || m = 8 then q
  else if m = 3 || m = 5 || m = 6 || m = 9 || m = 10 then q + p
  else 2 * q

theorem vamos_ray_star_bound (p q : Int) (hstar : starIneq (vamosRayScaled p q) ≥ 0) :
    53 * p ≥ 29 * q := by
  dsimp [starIneq, ing4Val, cmi4Val, vamosRayScaled] at hstar
  omega

def sj6_gc_nonshannon_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 53),
  (.topMono 0, 31),
  (.topMono 1, 44),
  (.topMono 2, 23),
  (.topMono 3, 39),
  (.topMono 4, 44),
  (.topMono 5, 2),
  (.submod 0 1 12, 10),
  (.submod 0 1 52, 8),
  (.submod 0 1 60, 15),
  (.submod 0 2 18, 1),
  (.submod 0 3 4, 20),
  (.submod 0 3 18, 3),
  (.submod 0 3 54, 16),
  (.submod 0 4 12, 10),
  (.submod 0 4 44, 15),
  (.submod 0 4 46, 8),
  (.submod 1 2 57, 11),
  (.submod 1 3 53, 28),
  (.submod 1 4 0, 9),
  (.submod 1 4 45, 35),
  (.submod 1 5 25, 1),
  (.submod 2 3 19, 1),
  (.submod 2 3 51, 3),
  (.submod 2 4 43, 11),
  (.submod 2 5 11, 10),
  (.submod 2 5 19, 3),
  (.submod 2 5 25, 10),
  (.submod 3 4 37, 20),
  (.submod 3 4 38, 8),
  (.submod 3 5 23, 3),
  (.submod 4 5 11, 1),
  (.hxCore, 53),
  (.ineq .star 0 3 2 1, 1)
]

def sj6_gc_nonshannon_eq : List (Nat × Nat × Int) :=
[
  (0, 10, 11),
  (0, 24, 11),
  (1, 16, 9),
  (2, 0, 30),
  (3, 0, 14),
  (4, 2, 9),
  (5, 5, 20),
  (5, 6, 8),
  (5, 12, 15),
  (5, 20, 8)
]

theorem sj6_gc_nonshannon_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 6 SJ6_GC_RX u H)
    (hstar : SatisfiesStar H) :
    53 * H (1 <<< 6) ≥ 135 * u := by
  have hub := evalICUb_ge 6 6 SJ6_GC_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    true false false (fun _ => hstar) (fun h => by cases h) (fun h => by cases h)
    sj6_gc_nonshannon_ub (by decide)
  have heq := evalICEq_eq 6 6 SJ6_GC_RX u H hc (by decide) sj6_gc_nonshannon_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 7
    (expandICUb 6 28 26 22 14 sj6_gc_nonshannon_ub ++
     expandICEq sj6_gc_nonshannon_eq)
    [(64, 53)]
    (by decide) (by decide) (by decide) (gExtCore 6 6 u H)
  have hrhs : sumICUbRhs 6 28 26 22 14 sj6_gc_nonshannon_ub +
              sumICEqRhs sj6_gc_nonshannon_eq = 135 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 53 * H (1 <<< 6) ≥ (135 : Int) * u := by
    have hmul : (sumICUbRhs 6 28 26 22 14 sj6_gc_nonshannon_ub +
                 sumICEqRhs sj6_gc_nonshannon_eq) * u = (135 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

def sj6_gc_linear_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 5),
  (.topMono 0, 3),
  (.topMono 1, 4),
  (.topMono 2, 2),
  (.topMono 3, 4),
  (.topMono 4, 4),
  (.submod 0 1 4, 1),
  (.submod 0 1 60, 2),
  (.submod 0 3 6, 1),
  (.submod 0 3 20, 1),
  (.submod 0 3 54, 2),
  (.submod 0 4 4, 1),
  (.submod 0 4 38, 1),
  (.submod 0 4 46, 1),
  (.submod 1 2 57, 1),
  (.submod 1 3 37, 2),
  (.submod 1 3 52, 1),
  (.submod 1 4 0, 1),
  (.submod 1 4 44, 1),
  (.submod 1 4 45, 2),
  (.submod 2 4 43, 1),
  (.submod 2 5 11, 1),
  (.submod 2 5 25, 1),
  (.submod 3 4 39, 3),
  (.hxCore, 5),
  (.ineq .ing 0 3 1 2, 1)
]

def sj6_gc_linear_eq : List (Nat × Nat × Int) :=
[
  (0, 10, 1),
  (0, 24, 1),
  (1, 16, 1),
  (2, 0, 3),
  (3, 0, 1),
  (4, 2, 1),
  (5, 5, 2),
  (5, 6, 1),
  (5, 12, 1),
  (5, 20, 1)
]

theorem sj6_gc_linear_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 6 SJ6_GC_RX u H)
    (hing : SatisfiesIngleton H) :
    5 * H (1 <<< 6) ≥ 13 * u := by
  have hub := evalICUb_ge 6 6 SJ6_GC_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    false false true (fun h => by cases h) (fun h => by cases h) (fun _ => hing)
    sj6_gc_linear_ub (by decide)
  have heq := evalICEq_eq 6 6 SJ6_GC_RX u H hc (by decide) sj6_gc_linear_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 7
    (expandICUb 6 28 26 22 14 sj6_gc_linear_ub ++
     expandICEq sj6_gc_linear_eq)
    [(64, 5)]
    (by decide) (by decide) (by decide) (gExtCore 6 6 u H)
  have hrhs : sumICUbRhs 6 28 26 22 14 sj6_gc_linear_ub +
              sumICEqRhs sj6_gc_linear_eq = 13 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 5 * H (1 <<< 6) ≥ (13 : Int) * u := by
    have hmul : (sumICUbRhs 6 28 26 22 14 sj6_gc_linear_ub +
                 sumICEqRhs sj6_gc_linear_eq) * u = (13 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

def sj11_nonshannon_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 4172),
  (.topMono 2, 971),
  (.topMono 3, 919),
  (.submod 0 2 58, 177),
  (.submod 0 3 20, 794),
  (.submod 0 3 54, 919),
  (.submod 0 4 4, 794),
  (.submod 1 2 25, 794),
  (.submod 1 4 0, 742),
  (.submod 1 5 8, 746),
  (.submod 2 3 18, 350),
  (.submod 2 5 10, 746),
  (.submod 2 5 26, 177),
  (.submod 2 5 27, 794),
  (.submod 3 4 38, 746),
  (.submod 3 5 22, 173),
  (.outerRx 6 5, 794),
  (.outerRx 7 10, 742),
  (.outerRx 8 12, 1148),
  (.outerRx 9 20, 742),
  (.outerRx 10 40, 746),
  (.ineq .star 0 3 1 2, 56),
  (.ineq .c163 0 3 2 1, 1),
  (.ineq .c163 3 0 1 2, 13)
]

def sj11_nonshannon_eq : List (Nat × Nat × Int) :=
[
  (0, 24, 794),
  (1, 16, 742),
  (2, 0, 1713),
  (3, 0, 1717),
  (4, 2, 742),
  (5, 6, 746)
]

theorem sj11_nonshannon_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 11 SJ11_RX u H)
    (hstar : SatisfiesStar H) (hc163 : SatisfiesC163 H) :
    298 * H (1 <<< 11) ≥ 759 * u := by
  have hub := evalICUb_ge 11 6 SJ11_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    true true false (fun _ => hstar) (fun _ => hc163) (fun h => by cases h)
    sj11_nonshannon_ub (by decide)
  have heq := evalICEq_eq 11 6 SJ11_RX u H hc (by decide) sj11_nonshannon_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 7
    (expandICUb 6 28 26 22 14 sj11_nonshannon_ub ++
     expandICEq sj11_nonshannon_eq)
    [(64, 4172)]
    (by decide) (by decide) (by decide) (gExtCore 11 6 u H)
  have hrhs : sumICUbRhs 6 28 26 22 14 sj11_nonshannon_ub +
              sumICEqRhs sj11_nonshannon_eq = 10626 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 4172 * H (1 <<< 11) ≥ (10626 : Int) * u := by
    have hmul : (sumICUbRhs 6 28 26 22 14 sj11_nonshannon_ub +
                 sumICEqRhs sj11_nonshannon_eq) * u = (10626 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

def sj11_linear_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 5),
  (.topMono 2, 1),
  (.topMono 3, 1),
  (.submod 0 3 20, 1),
  (.submod 0 3 38, 1),
  (.submod 0 4 4, 1),
  (.submod 1 2 25, 1),
  (.submod 1 4 0, 1),
  (.submod 1 5 8, 1),
  (.submod 2 5 10, 1),
  (.submod 2 5 27, 1),
  (.submod 3 4 39, 1),
  (.outerRx 6 5, 1),
  (.outerRx 7 10, 1),
  (.outerRx 8 12, 1),
  (.outerRx 9 20, 1),
  (.outerRx 10 40, 1),
  (.ineq .ing 0 3 1 2, 1)
]

def sj11_linear_eq : List (Nat × Nat × Int) :=
[
  (0, 24, 1),
  (1, 16, 1),
  (2, 0, 2),
  (3, 0, 2),
  (4, 2, 1),
  (5, 6, 1)
]

theorem sj11_linear_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 11 SJ11_RX u H)
    (hing : SatisfiesIngleton H) :
    5 * H (1 <<< 11) ≥ 13 * u := by
  have hub := evalICUb_ge 11 6 SJ11_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    false false true (fun h => by cases h) (fun h => by cases h) (fun _ => hing)
    sj11_linear_ub (by decide)
  have heq := evalICEq_eq 11 6 SJ11_RX u H hc (by decide) sj11_linear_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 7
    (expandICUb 6 28 26 22 14 sj11_linear_ub ++
     expandICEq sj11_linear_eq)
    [(64, 5)]
    (by decide) (by decide) (by decide) (gExtCore 11 6 u H)
  have hrhs : sumICUbRhs 6 28 26 22 14 sj11_linear_ub +
              sumICEqRhs sj11_linear_eq = 13 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 5 * H (1 <<< 11) ≥ (13 : Int) * u := by
    have hmul : (sumICUbRhs 6 28 26 22 14 sj11_linear_ub +
                 sumICEqRhs sj11_linear_eq) * u = (13 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

def fig8_nonshannon_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 63),
  (.topMono 0, 10),
  (.topMono 1, 10),
  (.topMono 2, 21),
  (.topMono 3, 28),
  (.topMono 4, 10),
  (.topMono 5, 10),
  (.topMono 6, 20),
  (.submod 0 2 10, 10),
  (.submod 0 2 58, 10),
  (.submod 0 2 114, 1),
  (.submod 0 3 2, 13),
  (.submod 0 3 68, 5),
  (.submod 0 3 114, 10),
  (.submod 0 4 2, 16),
  (.submod 0 4 10, 3),
  (.submod 0 4 110, 10),
  (.submod 0 6 62, 10),
  (.submod 1 3 101, 5),
  (.submod 1 4 0, 29),
  (.submod 1 4 44, 10),
  (.submod 1 4 77, 5),
  (.submod 1 4 109, 5),
  (.submod 1 5 16, 19),
  (.submod 1 5 69, 5),
  (.submod 1 5 93, 5),
  (.submod 1 6 13, 10),
  (.submod 2 3 19, 13),
  (.submod 2 3 115, 11),
  (.submod 2 5 18, 1),
  (.submod 2 5 24, 10),
  (.submod 2 5 91, 10),
  (.submod 2 6 8, 5),
  (.submod 2 6 27, 10),
  (.submod 2 6 50, 1),
  (.submod 2 6 59, 10),
  (.submod 3 4 71, 5),
  (.submod 3 5 16, 10),
  (.submod 3 5 87, 18),
  (.submod 3 6 23, 13),
  (.submod 3 6 50, 10),
  (.submod 4 6 46, 10),
  (.submod 5 6 31, 10),
  (.hxCore, 20),
  (.outerRx 7 6, 8),
  (.outerRx 8 10, 11),
  (.outerRx 9 20, 8),
  (.outerRx 10 24, 11),
  (.outerRx 11 72, 5),
  (.ineq .star 0 3 2 1, 1)
]

def fig8_nonshannon_eq : List (Nat × Nat × Int) :=
[
  (0, 12, 10),
  (1, 48, 29),
  (2, 0, 15),
  (3, 0, 19),
  (4, 3, 29),
  (5, 12, 10),
  (6, 4, 5)
]

theorem fig8_nonshannon_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 12 SJ_FIG8_RX u H)
    (hstar : SatisfiesStar H) :
    63 * H (1 <<< 12) ≥ 160 * u := by
  have hub := evalICUb_ge 12 7 SJ_FIG8_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    true false false (fun _ => hstar) (fun h => by cases h) (fun h => by cases h)
    fig8_nonshannon_ub (by decide)
  have heq := evalICEq_eq 12 7 SJ_FIG8_RX u H hc (by decide) fig8_nonshannon_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 8
    (expandICUb 7 28 26 22 14 fig8_nonshannon_ub ++
     expandICEq fig8_nonshannon_eq)
    [(128, 63)]
    (by decide) (by decide) (by decide) (gExtCore 12 7 u H)
  have hrhs : sumICUbRhs 7 28 26 22 14 fig8_nonshannon_ub +
              sumICEqRhs fig8_nonshannon_eq = 160 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 63 * H (1 <<< 12) ≥ (160 : Int) * u := by
    have hmul : (sumICUbRhs 7 28 26 22 14 fig8_nonshannon_ub +
                 sumICEqRhs fig8_nonshannon_eq) * u = (160 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

def fig8_linear_ub : List (ICUbKind × Int) :=
[
  (.nonneg0, 7),
  (.topMono 0, 1),
  (.topMono 1, 1),
  (.topMono 2, 2),
  (.topMono 3, 3),
  (.topMono 4, 1),
  (.topMono 5, 1),
  (.topMono 6, 2),
  (.submod 0 2 2, 1),
  (.submod 0 2 114, 1),
  (.submod 0 3 6, 1),
  (.submod 0 3 54, 1),
  (.submod 0 3 86, 1),
  (.submod 0 4 2, 2),
  (.submod 0 4 110, 1),
  (.submod 0 6 46, 1),
  (.submod 1 3 84, 1),
  (.submod 1 4 0, 1),
  (.submod 1 4 32, 2),
  (.submod 1 4 44, 1),
  (.submod 1 4 109, 1),
  (.submod 1 5 0, 2),
  (.submod 1 5 13, 1),
  (.submod 1 6 45, 1),
  (.submod 2 3 51, 1),
  (.submod 2 3 83, 1),
  (.submod 2 5 24, 1),
  (.submod 2 5 91, 1),
  (.submod 2 6 8, 1),
  (.submod 2 6 50, 1),
  (.submod 2 6 59, 1),
  (.submod 3 4 68, 1),
  (.submod 3 5 16, 1),
  (.submod 3 5 87, 2),
  (.submod 3 6 55, 2),
  (.submod 4 6 47, 1),
  (.submod 5 6 19, 1),
  (.hxCore, 2),
  (.outerRx 7 6, 1),
  (.outerRx 8 10, 1),
  (.outerRx 9 20, 1),
  (.outerRx 10 24, 1),
  (.outerRx 11 72, 1),
  (.ineq .ing 0 3 1 2, 1)
]

def fig8_linear_eq : List (Nat × Nat × Int) :=
[
  (0, 12, 1),
  (1, 48, 3),
  (2, 0, 2),
  (3, 0, 2),
  (4, 3, 3),
  (5, 12, 1),
  (6, 4, 1)
]

theorem fig8_linear_converse (u : Int) (H : Nat → Int)
    (hc : IndexCodingCode 12 SJ_FIG8_RX u H)
    (hing : SatisfiesIngleton H) :
    7 * H (1 <<< 12) ≥ 18 * u := by
  have hub := evalICUb_ge 12 7 SJ_FIG8_RX u H hc
    28 26 22 14
    (by decide) (by decide) (by decide) (by decide)
    false false true (fun h => by cases h) (fun h => by cases h) (fun _ => hing)
    fig8_linear_ub (by decide)
  have heq := evalICEq_eq 12 7 SJ_FIG8_RX u H hc (by decide) fig8_linear_eq (by decide)
  have hid := evalLin_eq_of_trie_eq 8
    (expandICUb 7 28 26 22 14 fig8_linear_ub ++
     expandICEq fig8_linear_eq)
    [(128, 7)]
    (by decide) (by decide) (by decide) (gExtCore 12 7 u H)
  have hrhs : sumICUbRhs 7 28 26 22 14 fig8_linear_ub +
              sumICEqRhs fig8_linear_eq = 18 := by decide
  rw [evalLin_append] at hid
  simp only [evalLin, gExtCore, Nat.lt_irrefl, ite_false] at hid
  have hcomb : 7 * H (1 <<< 12) ≥ (18 : Int) * u := by
    have hmul : (sumICUbRhs 7 28 26 22 14 fig8_linear_ub +
                 sumICEqRhs fig8_linear_eq) * u = (18 : Int) * u := by rw [hrhs]
    rw [Int.add_mul] at hmul
    omega
  omega

end NonShannonIndexCoding
