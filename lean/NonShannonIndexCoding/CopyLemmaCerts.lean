import NonShannonIndexCoding.Core

/-
  NonShannonIndexCoding.CopyLemmaCerts
  Pure-Init kernel-verified proofs from raw textbook Shannon + 3-step Copy-Lemma axioms:
    1. `star_from_copy_lemma`: 9-variable copy program S9A implies `(*)`:
       `5*Ing(a,b;c,d) + I(a;b|c) + 3*I(a;b|d) + 2*I(a;c|b) + 2*I(b;c|a) + 3*I(a;d|b) + 3*I(b;d|a) >= 0`.
    2. `c163_from_copy_lemma`: 8-variable copy program C163 implies Csirmaz #163 / DFZ #82:
       `8*Ing + 9*I(a;b|c) + 9*I(a;c|b) + 5*I(b;c|a) >= 0` (under C<->D relabeling).
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

set_option maxRecDepth 8192

namespace NonShannonIndexCoding

/-- Textbook Shannon submodularity & normalization on `n` random variables (`2^n` masks). -/
structure ShannonSubmod (n : Nat) (h : Nat → Int) : Prop where
  h_zero : h 0 = 0
  h_submod : ∀ i j s : Nat, i < j → j < n → s < 2 ^ n →
    (s &&& ((1 <<< i) ||| (1 <<< j))) = 0 →
    h (s ||| (1 <<< i)) + h (s ||| (1 <<< j)) - h s - h (s ||| (1 <<< i) ||| (1 <<< j)) ≥ 0

/-- Bitwise copy bijection for a copy step replacing variables `src` by `dst` while fixing `cond`. -/
def isCopyMarginalPair (src cond dst : List Nat) (u v : Nat) : Bool :=
  let allMask := (src ++ cond).foldl (fun acc x => acc ||| (1 <<< x)) 0
  let checkDir (a b : Nat) : Bool :=
    if (a &&& allMask) != a then false
    else
      let pairs := List.zip src dst
      let img := (cond.foldl (fun acc c => if a &&& (1 <<< c) != 0 then acc ||| (1 <<< c) else acc) 0) |||
                 (pairs.foldl (fun acc p => if a &&& (1 <<< p.1) != 0 then acc ||| (1 <<< p.2) else acc) 0)
      img == b
  checkDir u v || checkDir v u

/-- Textbook Copy-Lemma axioms for a single step copying `src` over `cond` to fresh `dst`
    given existing variables `0 .. oldN - 1`. -/
structure CopyStepAxioms (oldN : Nat) (src cond dst : List Nat) (h : Nat → Int) : Prop where
  h_marg : ∀ u v : Nat, isCopyMarginalPair src cond dst u v = true → h u - h v = 0
  h_ci :
    let mC := cond.foldl (fun acc x => acc ||| (1 <<< x)) 0
    let mT := dst.foldl (fun acc x => acc ||| (1 <<< x)) 0
    let mO := 2 ^ oldN - 1
    h (mT ||| mC) + h mO - h (mT ||| mO) - h mC = 0

/-- Expand a weighted submodularity list into raw `(mask, coeff)` terms. -/
def expandSubmod : List (Nat × Nat × Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, j, s, w) :: rest =>
    (s ||| (1 <<< i), w) :: (s ||| (1 <<< j), w) :: (s, -w) :: (s ||| (1 <<< i) ||| (1 <<< j), -w) ::
    expandSubmod rest

/-- Expand a weighted CI list `(step, m1, m2, m3, m4, w)` into raw `(mask, coeff)` terms. -/
def expandCI : List (Nat × Nat × Nat × Nat × Nat × Int) → List (Nat × Int)
  | [] => []
  | (_, m1, m2, m3, m4, w) :: rest =>
    (m1, w) :: (m2, w) :: (m3, -w) :: (m4, -w) :: expandCI rest

/-- Expand a weighted marginal list `(step, u, v, w)` into raw `(mask, coeff)` terms. -/
def expandMarg : List (Nat × Nat × Nat × Int) → List (Nat × Int)
  | [] => []
  | (_, u, v, w) :: rest => (u, w) :: (v, -w) :: expandMarg rest

def validSubmodList (n : Nat) : List (Nat × Nat × Nat × Int) → Bool
  | [] => true
  | (i, j, s, w) :: rest =>
    decide (i < j) && decide (j < n) && decide (s < 2 ^ n) &&
    decide ((s &&& ((1 <<< i) ||| (1 <<< j))) = 0) && decide (w ≥ 0) &&
    validSubmodList n rest

theorem evalLin_expandSubmod_nonneg (n : Nat) (h : Nat → Int) (hs : ShannonSubmod n h)
    (ts : List (Nat × Nat × Nat × Int)) (hv : validSubmodList n ts = true) :
    evalLin (expandSubmod ts) h ≥ 0 := by
  induction ts with
  | nil => simp [expandSubmod, evalLin]
  | cons x rest ih =>
    rcases x with ⟨i, j, s, w⟩
    simp only [validSubmodList, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨hij, hjn⟩, hsn⟩, hdisj⟩, hw⟩, hrest⟩
    have h1 := hs.h_submod i j s hij hjn hsn hdisj
    have hmul : w * (h (s ||| (1 <<< i)) + h (s ||| (1 <<< j)) - h s - h (s ||| (1 <<< i) ||| (1 <<< j))) ≥ 0 :=
      Int.mul_nonneg hw h1
    have htail := ih hrest
    simp only [expandSubmod, evalLin]
    have hexp :
        w * h (s ||| (1 <<< i)) + (w * h (s ||| (1 <<< j)) + ((-w) * h s + (-w) * h (s ||| (1 <<< i) ||| (1 <<< j)))) =
        w * (h (s ||| (1 <<< i)) + h (s ||| (1 <<< j)) - h s - h (s ||| (1 <<< i) ||| (1 <<< j))) := by
      simp only [Int.mul_add, Int.mul_sub, Int.neg_mul]
      omega
    omega

/-- Generic 3-step copy-program validator for CI & marginal terms. -/
def valid3StepCI (o0 : Nat) (c0 d0 : List Nat) (o1 : Nat) (c1 d1 : List Nat) (o2 : Nat) (c2 d2 : List Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Int) → Bool
  | [] => true
  | (st, m1, m2, m3, m4, _) :: rest =>
    let mk (o : Nat) (c d : List Nat) :=
      let mC := c.foldl (fun acc x => acc ||| (1 <<< x)) 0
      let mT := d.foldl (fun acc x => acc ||| (1 <<< x)) 0
      let mO := 2 ^ o - 1
      decide (m1 = (mT ||| mC)) && decide (m2 = mO) && decide (m3 = (mT ||| mO)) && decide (m4 = mC)
    let ok :=
      if st = 0 then mk o0 c0 d0
      else if st = 1 then mk o1 c1 d1
      else if st = 2 then mk o2 c2 d2
      else false
    ok && valid3StepCI o0 c0 d0 o1 c1 d1 o2 c2 d2 rest

def valid3StepMarg (s0 c0 d0 s1 c1 d1 s2 c2 d2 : List Nat) : List (Nat × Nat × Nat × Int) → Bool
  | [] => true
  | (st, u, v, _) :: rest =>
    let ok :=
      if st = 0 then isCopyMarginalPair s0 c0 d0 u v
      else if st = 1 then isCopyMarginalPair s1 c1 d1 u v
      else if st = 2 then isCopyMarginalPair s2 c2 d2 u v
      else false
    ok && valid3StepMarg s0 c0 d0 s1 c1 d1 s2 c2 d2 rest

theorem evalLin_expandCI_zero {o0 o1 o2 : Nat} {s0 c0 d0 s1 c1 d1 s2 c2 d2 : List Nat} {h : Nat → Int}
    (h0 : CopyStepAxioms o0 s0 c0 d0 h) (h1 : CopyStepAxioms o1 s1 c1 d1 h) (h2 : CopyStepAxioms o2 s2 c2 d2 h)
    (ts : List (Nat × Nat × Nat × Nat × Nat × Int))
    (hv : valid3StepCI o0 c0 d0 o1 c1 d1 o2 c2 d2 ts = true) :
    evalLin (expandCI ts) h = 0 := by
  induction ts with
  | nil => simp [expandCI, evalLin]
  | cons x rest ih =>
    rcases x with ⟨st, m1, m2, m3, m4, w⟩
    simp only [valid3StepCI, Bool.and_eq_true] at hv
    rcases hv with ⟨hok, hrest⟩
    have htail := ih hrest
    have hstep : h m1 + h m2 - h m3 - h m4 = 0 := by
      by_cases hs0 : st = 0
      · subst hs0
        simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        exact h0.h_ci
      · by_cases hs1 : st = 1
        · subst hs1
          simp only [hs0, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          exact h1.h_ci
        · by_cases hs2 : st = 2
          · subst hs2
            simp only [hs0, hs1, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hok
            rcases hok with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            exact h2.h_ci
          · simp [hs0, hs1, hs2] at hok
    simp only [expandCI, evalLin]
    have hlin : w * h m1 + (w * h m2 + ((-w) * h m3 + (-w) * h m4)) = w * (h m1 + h m2 - h m3 - h m4) := by
      simp only [Int.mul_add, Int.mul_sub, Int.neg_mul]
      omega
    rw [hstep, Int.mul_zero] at hlin
    omega

theorem evalLin_expandMarg_zero {o0 o1 o2 : Nat} {s0 c0 d0 s1 c1 d1 s2 c2 d2 : List Nat} {h : Nat → Int}
    (h0 : CopyStepAxioms o0 s0 c0 d0 h) (h1 : CopyStepAxioms o1 s1 c1 d1 h) (h2 : CopyStepAxioms o2 s2 c2 d2 h)
    (ts : List (Nat × Nat × Nat × Int))
    (hv : valid3StepMarg s0 c0 d0 s1 c1 d1 s2 c2 d2 ts = true) :
    evalLin (expandMarg ts) h = 0 := by
  induction ts with
  | nil => simp [expandMarg, evalLin]
  | cons x rest ih =>
    rcases x with ⟨st, u, v, w⟩
    simp only [valid3StepMarg, Bool.and_eq_true] at hv
    rcases hv with ⟨hok, hrest⟩
    have htail := ih hrest
    have hstep : h u - h v = 0 := by
      by_cases hs0 : st = 0
      · subst hs0; simp only [ite_true] at hok; exact h0.h_marg u v hok
      · by_cases hs1 : st = 1
        · subst hs1; simp only [hs0, ite_false, ite_true] at hok; exact h1.h_marg u v hok
        · by_cases hs2 : st = 2
          · subst hs2; simp only [hs0, hs1, ite_false, ite_true] at hok; exact h2.h_marg u v hok
          · simp [hs0, hs1, hs2] at hok
    simp only [expandMarg, evalLin]
    have hlin : w * h u + (-w) * h v = w * (h u - h v) := by
      simp only [Int.mul_sub, Int.neg_mul]; omega
    rw [hstep, Int.mul_zero] at hlin
    omega

/-! ### Theorem 1a: Exact 9-variable Copy-Lemma Proof of `(*)` (`[5; 1, 3, 2, 2, 3, 3, 0, 0]`) -/

def starSubmodCert : List (Nat × Nat × Nat × Int) :=
[
  (0, 1, 24, 4),
  (0, 1, 36, 2),
  (0, 1, 80, 2),
  (0, 1, 200, 2),
  (0, 1, 260, 1),
  (0, 1, 360, 1),
  (0, 3, 48, 4),
  (0, 5, 332, 1),
  (0, 6, 40, 4),
  (0, 6, 48, 2),
  (0, 6, 136, 2),
  (0, 6, 190, 1),
  (0, 6, 270, 1),
  (0, 7, 14, 1),
  (0, 7, 32, 1),
  (0, 7, 78, 1),
  (0, 7, 110, 5),
  (0, 7, 256, 1),
  (0, 7, 382, 1),
  (0, 8, 28, 1),
  (1, 3, 49, 4),
  (1, 5, 65, 1),
  (1, 5, 137, 1),
  (1, 5, 461, 2),
  (1, 6, 12, 1),
  (1, 6, 49, 2),
  (1, 6, 61, 1),
  (1, 6, 268, 1),
  (1, 6, 384, 1),
  (1, 8, 173, 1),
  (1, 8, 253, 1),
  (2, 3, 64, 1),
  (2, 3, 352, 1),
  (2, 4, 11, 19),
  (2, 4, 235, 7),
  (2, 4, 291, 2),
  (2, 5, 1, 2),
  (2, 5, 2, 2),
  (2, 5, 27, 19),
  (2, 5, 139, 1),
  (2, 5, 321, 1),
  (2, 6, 11, 1),
  (2, 6, 32, 1),
  (2, 6, 43, 6),
  (2, 6, 256, 1),
  (2, 6, 297, 1),
  (2, 7, 74, 2),
  (2, 7, 106, 5),
  (2, 7, 331, 2),
  (2, 7, 362, 1),
  (2, 8, 1, 1),
  (2, 8, 2, 1),
  (2, 8, 99, 1),
  (2, 8, 123, 1),
  (2, 8, 169, 1),
  (2, 8, 203, 1),
  (3, 4, 1, 4),
  (3, 4, 2, 4),
  (3, 4, 35, 13),
  (3, 4, 103, 1),
  (3, 4, 227, 4),
  (3, 4, 295, 1),
  (3, 4, 355, 1),
  (3, 5, 1, 6),
  (3, 5, 2, 10),
  (3, 5, 7, 2),
  (3, 5, 19, 4),
  (3, 5, 65, 1),
  (3, 5, 453, 1),
  (3, 7, 1, 1),
  (3, 7, 289, 1),
  (3, 8, 7, 1),
  (3, 8, 67, 1),
  (3, 8, 97, 2),
  (3, 8, 119, 1),
  (3, 8, 194, 1),
  (4, 5, 8, 4),
  (4, 5, 64, 2),
  (4, 6, 1, 2),
  (4, 6, 2, 2),
  (4, 6, 43, 2),
  (4, 6, 142, 1),
  (4, 6, 291, 1),
  (4, 6, 295, 1),
  (4, 6, 301, 1),
  (4, 7, 99, 4),
  (4, 7, 107, 3),
  (4, 7, 303, 1),
  (4, 7, 335, 1),
  (4, 7, 366, 1),
  (4, 8, 12, 1),
  (4, 8, 35, 3),
  (4, 8, 239, 2),
  (5, 6, 19, 2),
  (5, 6, 158, 1),
  (5, 7, 325, 1),
  (5, 7, 333, 1),
  (5, 7, 351, 1),
  (5, 8, 29, 1),
  (5, 8, 68, 1),
  (5, 8, 129, 1),
  (5, 8, 202, 1),
  (6, 8, 191, 1),
  (7, 8, 2, 1),
  (7, 8, 64, 1),
  (7, 8, 75, 3),
  (7, 8, 125, 1)
]

def starCICert : List (Nat × Nat × Nat × Nat × Nat × Int) :=
[
  (0, 51, 15, 63, 3, (-28 : Int)),
  (1, 234, 63, 255, 42, (-10 : Int)),
  (2, 355, 255, 511, 99, (-6 : Int))
]

def starMargCert : List (Nat × Nat × Nat × Int) :=
[
  (1, 1, 64, (-4 : Int)),
  (1, 3, 66, 2),
  (0, 4, 32, (-2 : Int)),
  (1, 33, 96, 3),
  (0, 5, 33, 12),
  (1, 5, 192, 1),
  (0, 6, 34, 12),
  (1, 6, 130, 1),
  (0, 7, 35, (-16 : Int)),
  (1, 7, 194, (-1 : Int)),
  (2, 8, 256, (-2 : Int)),
  (0, 9, 17, 6),
  (2, 72, 320, 2),
  (1, 9, 72, 3),
  (2, 9, 257, 2),
  (0, 10, 18, 6),
  (2, 10, 258, 2),
  (0, 11, 19, (-6 : Int)),
  (1, 11, 74, (-2 : Int)),
  (0, 12, 48, (-6 : Int)),
  (1, 12, 136, (-2 : Int)),
  (1, 15, 202, 4),
  (1, 36, 160, 1),
  (2, 104, 352, (-1 : Int)),
  (1, 41, 104, 3),
  (2, 41, 289, (-1 : Int)),
  (1, 43, 106, (-5 : Int)),
  (1, 47, 234, (-4 : Int)),
  (2, 73, 321, (-1 : Int)),
  (2, 75, 323, 1),
  (2, 105, 353, 3),
  (2, 107, 355, (-5 : Int))
]

def starRHSTerms : List (Nat × Int) :=
[
  (1, (-20 : Int)), (2, (-20 : Int)), (3, 30), (4, (-2 : Int)), (5, 16), (6, 16),
  (7, (-20 : Int)), (8, (-6 : Int)), (9, 22), (10, 22), (11, (-28 : Int)), (12, (-10 : Int))
]

theorem star_rhs_eq (h : Nat → Int) (h0 : h 0 = 0) :
    evalLin starRHSTerms h = 2 * starIneq h := by
  dsimp [starRHSTerms, evalLin, starIneq, ing4Val, cmi4Val]
  rw [h0]
  omega

/-- **Theorem 1a (Pure-Init Copy-Lemma Proof of `(*)`):**
    For EVERY 9-variable Shannon entropy function `h` satisfying the 3 copy-lemma steps of `S9A`:
      - Step 1: `(D, C) : (B, A) → (D', C')`   (`[3,2]` over `[1,0]` to `[4,5]`),
      - Step 2: `(A, C) : (B, D, C') → (A', C'')` (`[0,2]` over `[1,3,5]` to `[6,7]`),
      - Step 3: `D : (A, B, C', A') → D''`     (`[3]` over `[0,1,5,6]` to `[8]`),
    the 4-variable inequality `(*)` holds unconditionally (`starIneq h ≥ 0`). -/
theorem star_from_copy_lemma (h : Nat → Int)
    (hs : ShannonSubmod 9 h)
    (hc0 : CopyStepAxioms 4 [3, 2] [1, 0] [4, 5] h)
    (hc1 : CopyStepAxioms 6 [0, 2] [1, 3, 5] [6, 7] h)
    (hc2 : CopyStepAxioms 8 [3] [0, 1, 5, 6] [8] h) :
    starIneq h ≥ 0 := by
  have hsub := evalLin_expandSubmod_nonneg 9 h hs starSubmodCert (by decide)
  have hci := evalLin_expandCI_zero hc0 hc1 hc2 starCICert (by decide)
  have hmg := evalLin_expandMarg_zero hc0 hc1 hc2 starMargCert (by decide)
  have hid := evalLin_eq_of_trie_eq 9
    (expandSubmod starSubmodCert ++ expandCI starCICert ++ expandMarg starMargCert)
    starRHSTerms
    (by decide) (by decide) (by decide) h
  rw [evalLin_append, evalLin_append, hci, hmg, star_rhs_eq h hs.h_zero] at hid
  omega

/-! ### Theorem 1b: Exact 8-variable Copy-Lemma Proof of `C163` (`[8; 9, 0, 9, 5, 0, 0, 0, 0]`) -/

def c163SubmodCert : List (Nat × Nat × Nat × Int) :=
[
  (0, 1, 20, 8),
  (0, 1, 68, 3),
  (0, 1, 132, 2),
  (0, 1, 200, 2),
  (0, 1, 216, 2),
  (0, 4, 2, 18),
  (0, 4, 8, 12),
  (0, 4, 42, 2),
  (0, 4, 46, 12),
  (0, 4, 238, 2),
  (0, 5, 14, 12),
  (0, 5, 26, 6),
  (0, 5, 30, 20),
  (0, 5, 202, 2),
  (0, 5, 206, 2),
  (0, 5, 222, 4),
  (0, 6, 14, 1),
  (0, 6, 60, 2),
  (0, 7, 78, 2),
  (1, 4, 12, 12),
  (1, 4, 96, 1),
  (1, 4, 205, 2),
  (1, 4, 224, 2),
  (1, 6, 12, 1),
  (1, 6, 40, 1),
  (1, 6, 61, 2),
  (1, 6, 168, 2),
  (1, 7, 40, 2),
  (1, 7, 92, 2),
  (2, 3, 16, 10),
  (2, 3, 64, 1),
  (2, 3, 208, 2),
  (2, 4, 1, 8),
  (2, 4, 2, 8),
  (2, 4, 43, 2),
  (2, 4, 64, 2),
  (2, 4, 74, 2),
  (2, 4, 75, 14),
  (2, 4, 128, 2),
  (2, 4, 201, 2),
  (2, 4, 235, 6),
  (2, 5, 26, 34),
  (2, 5, 75, 2),
  (2, 5, 90, 2),
  (2, 5, 203, 6),
  (2, 5, 218, 2),
  (2, 6, 1, 3),
  (2, 6, 2, 3),
  (2, 6, 11, 14),
  (2, 6, 131, 2),
  (2, 6, 139, 6),
  (2, 7, 1, 2),
  (2, 7, 2, 2),
  (2, 7, 11, 6),
  (2, 7, 91, 2),
  (3, 4, 7, 8),
  (3, 5, 64, 1),
  (3, 5, 192, 2),
  (3, 6, 7, 5),
  (3, 6, 17, 8),
  (3, 6, 50, 1),
  (3, 6, 51, 6),
  (3, 6, 178, 2),
  (3, 7, 19, 4),
  (3, 7, 50, 2),
  (3, 7, 71, 2),
  (3, 7, 81, 4),
  (4, 6, 42, 1),
  (4, 6, 47, 2),
  (4, 7, 107, 2),
  (5, 6, 2, 3),
  (5, 6, 16, 1),
  (5, 6, 19, 6),
  (5, 6, 28, 2),
  (5, 6, 30, 2),
  (5, 6, 31, 12),
  (5, 6, 144, 2),
  (5, 7, 16, 2),
  (5, 7, 27, 4),
  (5, 7, 66, 2),
  (5, 7, 94, 4),
  (6, 7, 20, 2),
  (6, 7, 59, 4)
]

def c163CICert : List (Nat × Nat × Nat × Nat × Nat × Int) :=
[
  (0, 58, 15, 63, 10, (-46 : Int)),
  (1, 83, 63, 127, 19, (-28 : Int)),
  (2, 211, 127, 255, 83, (-12 : Int))
]

def c163MargCert : List (Nat × Nat × Nat × Int) :=
[
  (0, 1, 16, (-13 : Int)),
  (0, 3, 18, 26),
  (0, 5, 48, 3),
  (0, 6, 34, 3),
  (0, 7, 50, (-3 : Int)),
  (1, 8, 64, (-4 : Int)),
  (2, 8, 128, (-2 : Int)),
  (1, 24, 80, 3),
  (2, 24, 144, 2),
  (0, 9, 24, 27),
  (1, 9, 65, 3),
  (2, 9, 129, 2),
  (1, 10, 66, 4),
  (2, 10, 130, 2),
  (0, 11, 26, (-40 : Int)),
  (2, 11, 131, (-2 : Int)),
  (0, 12, 40, (-3 : Int)),
  (1, 25, 81, 4),
  (1, 27, 83, (-10 : Int)),
  (2, 27, 147, 4),
  (2, 72, 192, (-2 : Int)),
  (2, 74, 194, 2),
  (2, 75, 195, 2),
  (2, 89, 209, 4),
  (2, 91, 211, (-12 : Int))
]

def c163RHSTerms : List (Nat × Int) :=
[
  (1, (-26 : Int)), (2, (-34 : Int)), (3, 44), (5, 16), (6, 16), (7, (-16 : Int)),
  (8, (-18 : Int)), (9, 44), (10, 52), (11, (-62 : Int)), (12, (-16 : Int))
]

theorem c163_rhs_eq (h : Nat → Int) (h0 : h 0 = 0) :
    evalLin c163RHSTerms h = 2 * c163Ineq (permFunc4 0 1 3 2 h) := by
  dsimp [c163RHSTerms, evalLin, c163Ineq, ing4Val, cmi4Val, permFunc4, permMask4]
  rw [h0]
  omega

/-- **Theorem 1b (Self-Contained Pure-Init Copy-Lemma Proof of Csirmaz #163 / DFZ #82):**
    For EVERY 8-variable Shannon entropy function `h` satisfying the 3 copy-lemma steps of `C163`:
      - Step 1: `(A, C) : (B, D) → (R, S)`    (`[0,2]` over `[1,3]` to `[4,5]`),
      - Step 2: `D : (A, B, R) → T`           (`[3]` over `[0,1,4]` to `[6]`),
      - Step 3: `D : (A, B, R, T) → U`        (`[3]` over `[0,1,4,6]` to `[7]`),
    the inequality `C163` holds unconditionally (`c163Ineq (permFunc4 0 1 3 2 h) ≥ 0`). -/
theorem c163_from_copy_lemma (h : Nat → Int)
    (hs : ShannonSubmod 8 h)
    (hc0 : CopyStepAxioms 4 [0, 2] [1, 3] [4, 5] h)
    (hc1 : CopyStepAxioms 6 [3] [0, 1, 4] [6] h)
    (hc2 : CopyStepAxioms 7 [3] [0, 1, 4, 6] [7] h) :
    c163Ineq (permFunc4 0 1 3 2 h) ≥ 0 := by
  have hsub := evalLin_expandSubmod_nonneg 8 h hs c163SubmodCert (by decide)
  have hci := evalLin_expandCI_zero hc0 hc1 hc2 c163CICert (by decide)
  have hmg := evalLin_expandMarg_zero hc0 hc1 hc2 c163MargCert (by decide)
  have hid := evalLin_eq_of_trie_eq 8
    (expandSubmod c163SubmodCert ++ expandCI c163CICert ++ expandMarg c163MargCert)
    c163RHSTerms
    (by decide) (by decide) (by decide) h
  rw [evalLin_append, evalLin_append, hci, hmg, c163_rhs_eq h hs.h_zero] at hid
  omega

end NonShannonIndexCoding
