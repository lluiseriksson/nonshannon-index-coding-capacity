/-
  NonShannonIndexCoding.Core
  Pure-Init Lean 4.36.0 reflection engine (fixed-depth binary trie `BinMap`)
  and 4-variable entropy / Ingleton / non-Shannon definitions.
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

namespace NonShannonIndexCoding

/-- Fixed-depth binary trie mapping integer keys `0 .. 2^d - 1` to `Int` coefficients. -/
inductive BinMap where
  | leaf (v : Int) : BinMap
  | node (l r : BinMap) : BinMap
  deriving DecidableEq

/-- The identically-zero trie of depth `d`. -/
def BinMap.zero : Nat → BinMap
  | 0 => .leaf 0
  | d + 1 => .node (BinMap.zero d) (BinMap.zero d)

/-- Add `c` to the entry at key `m` (lowest `d` bits) in a depth-`d` trie. -/
def BinMap.addAt : Nat → Nat → Int → BinMap → BinMap
  | 0, _, c, .leaf v => .leaf (v + c)
  | d + 1, m, c, .node l r =>
    if m % 2 = 0 then
      .node (BinMap.addAt d (m / 2) c l) r
    else
      .node l (BinMap.addAt d (m / 2) c r)
  | _, _, _, t => t

/-- Evaluate a depth-`d` trie against `h : Nat → Int`, shifted by bit-position `stride` and `base`. -/
def BinMap.eval : Nat → Nat → Nat → BinMap → (Nat → Int) → Int
  | 0, base, _, .leaf v, h => v * h base
  | d + 1, base, stride, .node l r, h =>
    BinMap.eval d base (stride * 2) l h + BinMap.eval d (base + stride) (stride * 2) r h
  | _, _, _, _, _ => 0

theorem BinMap.eval_zero (d base stride : Nat) (h : Nat → Int) :
    BinMap.eval d base stride (BinMap.zero d) h = 0 := by
  induction d generalizing base stride with
  | zero =>
    simp [BinMap.zero, BinMap.eval]
  | succ d ih =>
    simp [BinMap.zero, BinMap.eval, ih]

/-- Structural depth invariant for `BinMap`. -/
def BinMap.HasDepth : Nat → BinMap → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BinMap.HasDepth d l ∧ BinMap.HasDepth d r
  | _, _ => False

theorem BinMap.hasDepth_zero (d : Nat) : BinMap.HasDepth d (BinMap.zero d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem BinMap.hasDepth_addAt (d m : Nat) (c : Int) (t : BinMap) (ht : BinMap.HasDepth d t) :
    BinMap.HasDepth d (BinMap.addAt d m c t) := by
  induction d generalizing m t with
  | zero =>
    cases t with
    | leaf v => trivial
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [BinMap.addAt]
      split
      · exact ⟨ih (m / 2) l hl, hr⟩
      · exact ⟨hl, ih (m / 2) r hr⟩

theorem BinMap.eval_addAt (d m base stride : Nat) (c : Int) (t : BinMap)
    (ht : BinMap.HasDepth d t) (hm : m < 2 ^ d) (h : Nat → Int) :
    BinMap.eval d base stride (BinMap.addAt d m c t) h =
      BinMap.eval d base stride t h + c * h (base + m * stride) := by
  induction d generalizing m base stride t with
  | zero =>
    cases t with
    | leaf v =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [BinMap.addAt, BinMap.eval, Nat.zero_mul, Nat.add_zero]
      exact Int.add_mul v c (h base)
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      have hm2 : m / 2 < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        omega
      simp only [BinMap.addAt]
      split
      · rename_i heven
        simp only [BinMap.eval]
        rw [ih (m / 2) base (stride * 2) l hl hm2]
        have hidx : base + m / 2 * (stride * 2) = base + m * stride := by
          have : m / 2 * 2 = m := by omega
          calc
            base + m / 2 * (stride * 2) = base + (m / 2 * 2) * stride := by
              rw [Nat.mul_comm stride 2, ← Nat.mul_assoc]
            _ = base + m * stride := by rw [this]
        rw [hidx]
        omega
      · rename_i hodd
        simp only [BinMap.eval]
        rw [ih (m / 2) (base + stride) (stride * 2) r hr hm2]
        have hidx : base + stride + m / 2 * (stride * 2) = base + m * stride := by
          have h1 : m / 2 * 2 + 1 = m := by omega
          calc
            base + stride + m / 2 * (stride * 2)
                = base + (stride + (m / 2 * 2) * stride) := by
                  rw [Nat.mul_comm stride 2, ← Nat.mul_assoc, Nat.add_assoc]
            _ = base + ((m / 2 * 2) * stride + 1 * stride) := by
                  rw [Nat.one_mul, Nat.add_comm stride]
            _ = base + (m / 2 * 2 + 1) * stride := by
                  rw [← Nat.add_mul]
            _ = base + m * stride := by rw [h1]
        rw [hidx]
        omega

/-- Linear combination of mask evaluations `∑ (m, c) ∈ ts, c * h m`. -/
def evalLin : List (Nat × Int) → (Nat → Int) → Int
  | [], _ => 0
  | (m, c) :: rest, h => c * h m + evalLin rest h

/-- Accumulate a list of `(mask, coeff)` terms into a depth-`d` `BinMap`. -/
def insertAll (d : Nat) : List (Nat × Int) → BinMap → BinMap
  | [], t => t
  | (m, c) :: rest, t => insertAll d rest (BinMap.addAt d m c t)

def allKeysLt (bound : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (m, _) :: rest => decide (m < bound) && allKeysLt bound rest

theorem insertAll_eval (d : Nat) (ts : List (Nat × Int)) (t : BinMap)
    (ht : BinMap.HasDepth d t) (hk : allKeysLt (2 ^ d) ts = true) (h : Nat → Int) :
    BinMap.eval d 0 1 (insertAll d ts t) h = BinMap.eval d 0 1 t h + evalLin ts h := by
  induction ts generalizing t with
  | nil =>
    simp [insertAll, evalLin]
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    simp only [allKeysLt, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with ⟨hm, hrest⟩
    simp only [insertAll, evalLin]
    rw [ih (BinMap.addAt d m c t) (BinMap.hasDepth_addAt d m c t ht) hrest]
    rw [BinMap.eval_addAt d m 0 1 c t ht hm h]
    simp only [Nat.zero_add, Nat.mul_one]
    omega

/-- Master kernel-checked polynomial identity theorem: if two linear combinations
    accumulate to identical depth-`d` tries, their evaluations agree for EVERY `h : Nat → Int`. -/
theorem evalLin_eq_of_trie_eq (d : Nat) (lhs rhs : List (Nat × Int))
    (hl : allKeysLt (2 ^ d) lhs = true)
    (hr : allKeysLt (2 ^ d) rhs = true)
    (heq : insertAll d lhs (BinMap.zero d) = insertAll d rhs (BinMap.zero d))
    (h : Nat → Int) :
    evalLin lhs h = evalLin rhs h := by
  have h1 := insertAll_eval d lhs (BinMap.zero d) (BinMap.hasDepth_zero d) hl h
  have h2 := insertAll_eval d rhs (BinMap.zero d) (BinMap.hasDepth_zero d) hr h
  rw [BinMap.eval_zero] at h1 h2
  rw [heq] at h1
  omega

theorem evalLin_append (l1 l2 : List (Nat × Int)) (h : Nat → Int) :
    evalLin (l1 ++ l2) h = evalLin l1 h + evalLin l2 h := by
  induction l1 with
  | nil => simp [evalLin]
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    simp only [List.cons_append, evalLin, ih]
    omega

/-- Popcount (Hamming weight) on `Nat`, bounded by `bits` bit positions. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => (if x &&& 1 = 1 then 1 else 0) + popcountN b (x >>> 1)

/-- Standard 4-variable conditional mutual information `I(x; y | z)` for bitmasks on `0..15`. -/
def cmi4Val (x y z : Nat) (h : Nat → Int) : Int :=
  h (x ||| z) + h (y ||| z) - h (x ||| y ||| z) - h z

/-- Ingleton functional `Ing(a, b; c, d) = I(a;b|c) + I(a;b|d) + I(c;d) - I(a;b)` with `a=1, b=2, c=4, d=8`. -/
def ing4Val (h : Nat → Int) : Int :=
  cmi4Val 1 2 4 h + cmi4Val 1 2 8 h + cmi4Val 4 8 0 h - cmi4Val 1 2 0 h

/-- New 4-variable non-Shannon inequality `(*)` with balanced ratio `14/5 = 2.80`:
    `5*Ing(a,b;c,d) + I(a;b|c) + 3*I(a;b|d) + 2*I(a;c|b) + 2*I(b;c|a) + 3*I(a;d|b) + 3*I(b;d|a) >= 0`. -/
def starIneq (h : Nat → Int) : Int :=
  5 * ing4Val h
    + 1 * cmi4Val 1 2 4 h
    + 3 * cmi4Val 1 2 8 h
    + 2 * cmi4Val 1 4 2 h
    + 2 * cmi4Val 2 4 1 h
    + 3 * cmi4Val 1 8 2 h
    + 3 * cmi4Val 2 8 1 h

/-- Csirmaz #163 / DFZ #82 inequality `[8; 9, 0, 9, 5, 0, 0, 0, 0]` (ratio `23/8 = 2.875`). -/
def c163Ineq (h : Nat → Int) : Int :=
  8 * ing4Val h
    + 9 * cmi4Val 1 2 4 h
    + 9 * cmi4Val 1 4 2 h
    + 5 * cmi4Val 2 4 1 h

/-- Map a 4-bit mask `t ∈ 0..15` through permutation `(p0, p1, p2, p3)` of `0..3`. -/
def permMask4 (p0 p1 p2 p3 t : Nat) : Nat :=
  (if t &&& 1 ≠ 0 then 1 <<< p0 else 0) |||
  (if t &&& 2 ≠ 0 then 1 <<< p1 else 0) |||
  (if t &&& 4 ≠ 0 then 1 <<< p2 else 0) |||
  (if t &&& 8 ≠ 0 then 1 <<< p3 else 0)

/-- Pull back a 4-variable function `h` along permutation `(p0, p1, p2, p3)`. -/
def permFunc4 (p0 p1 p2 p3 : Nat) (h : Nat → Int) (t : Nat) : Int :=
  h (permMask4 p0 p1 p2 p3 t)

end NonShannonIndexCoding
