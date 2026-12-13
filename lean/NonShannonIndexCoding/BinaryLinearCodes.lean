import NonShannonIndexCoding.Core

/-
  NonShannonIndexCoding.BinaryLinearCodes
  Explicit binary (F_2!) zero-error vector-linear achievability codes and
  kernel-verified left-inverse linear decoding proofs for:
    - SJ6-GC (rate 5/13: 13x5 binary matrices, 10 receivers)
    - SJ11   (rate 5/13: 13x5 binary matrices, 11 receivers)
    - SJ-Fig8 (rate 7/18: 18x7 binary matrices, 12 receivers)
  Strengthens Sun-Jafar (2015) from "sufficiently large field" to the binary field F_2
  and closes the Lean 4 achievability obligations for SJ6-GC and SJ11.
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

namespace NonShannonIndexCoding

/-- XOR fold over `Nat` indices `0 .. bound - 1`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

theorem xorRange_zero (n : Nat) : xorRange n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorRange, ih]

theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange, ih]
    cases xorRange n f <;> cases xorRange n g <;> cases f n <;> cases g n <;> rfl

theorem xorRange_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorRange_single (n idx : Nat) (hidx : idx < n) (b : Bool) :
    xorRange n (fun i => if i = idx then b else false) = b := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorRange]
    by_cases h : n = idx
    · subst h
      have h0 : xorRange n (fun i => if i = n then b else false) = false := by
        rw [xorRange_congr n _ (fun _ => false) (fun i hi => by simp [Nat.ne_of_lt hi])]
        exact xorRange_zero n
      rw [h0]; simp
    · rw [ih (by omega)]; simp [h]

theorem xorRange_and_left (n : Nat) (a : Bool) (f : Nat → Bool) :
    (a && xorRange n f) = xorRange n (fun i => a && f i) := by
  cases a
  · simp [xorRange_zero]
  · simp

theorem xorRange_swap (n1 n2 : Nat) (f : Nat → Nat → Bool) :
    xorRange n1 (fun i => xorRange n2 (fun j => f i j)) =
    xorRange n2 (fun j => xorRange n1 (fun i => f i j)) := by
  induction n1 with
  | zero =>
    simp only [xorRange]
    symm
    exact xorRange_zero n2
  | succ n1 ih =>
    simp only [xorRange, ih]
    rw [← xorRange_xor]

/-- Safe Boolean matrix lookup (returns `false` out of bounds). -/
def matAt (M : List (List Bool)) (r c : Nat) : Bool :=
  match M[r]? with
  | some row => (row[c]?).getD false
  | none => false

/-- Safe lookup of precoder matrix `V_i`. -/
def getMat (Vs : List (List (List Bool))) (i : Nat) : List (List Bool) :=
  (Vs[i]?).getD []

/-- Broadcast encoder over F_2: `y_t = ⨁_{i < m} ⨁_{c < k} (V_i[t, c] ∧ w_i[c])`. -/
def encodeF2 (m n k : Nat) (Vs : List (List (List Bool))) (w : Nat → Nat → Bool) (t : Nat) : Bool :=
  if t < n then
    xorRange m (fun i => xorRange k (fun c => matAt (getMat Vs i) t c && w i c))
  else false

/-- Zero-error linear decoder over F_2 for receiver `(d, I)` using ONLY `y` and known
    side-information messages `j ∉ {d} ∪ I`. -/
def decodeF2 (m n k : Nat) (Vs : List (List (List Bool))) (D : List (List Bool))
    (d : Nat) (I : List Nat) (w : Nat → Nat → Bool) (y : Nat → Bool) (r : Nat) : Bool :=
  let ySide (t : Nat) : Bool :=
    xor (y t) (xorRange m (fun j =>
      if decide (j = d) || decide (j ∈ I) then false
      else xorRange k (fun c => matAt (getMat Vs j) t c && w j c)))
  xorRange n (fun t => matAt D r t && ySide t)

/-- Matrix-product check over F_2: `(D * V)[r, c] = ⨁_{t < n} (D[r, t] ∧ V[t, c])`. -/
def matMulEntryF2 (n : Nat) (D V : List (List Bool)) (r c : Nat) : Bool :=
  xorRange n (fun t => matAt D r t && matAt V t c)

def isIdentityF2 (n k : Nat) (D V : List (List Bool)) : Bool :=
  (List.range k).all (fun r => (List.range k).all (fun c => matMulEntryF2 n D V r c == decide (r = c)))

def isZeroF2 (n k : Nat) (D V : List (List Bool)) : Bool :=
  (List.range k).all (fun r => (List.range k).all (fun c => matMulEntryF2 n D V r c == false))

def checkCodeF2 (m n k : Nat) (Vs Ds : List (List (List Bool))) (rx : List (Nat × List Nat)) : Bool :=
  decide (Vs.length = m) && decide (Ds.length = rx.length) &&
  (List.zip Ds rx).all (fun (D, (d, I)) =>
    decide (d < m) && isIdentityF2 n k D (getMat Vs d) &&
    I.all (fun j => isZeroF2 n k D (getMat Vs j)))

theorem isIdentityF2_sound (n k : Nat) (D V : List (List Bool))
    (h : isIdentityF2 n k D V = true) (r c : Nat) (hr : r < k) (hc : c < k) :
    matMulEntryF2 n D V r c = decide (r = c) := by
  unfold isIdentityF2 at h
  rw [List.all_eq_true] at h
  have h1 := h r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.mpr hc)
  simpa using h2

theorem isZeroF2_sound (n k : Nat) (D V : List (List Bool))
    (h : isZeroF2 n k D V = true) (r c : Nat) (hr : r < k) (hc : c < k) :
    matMulEntryF2 n D V r c = false := by
  unfold isZeroF2 at h
  rw [List.all_eq_true] at h
  have h1 := h r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.mpr hc)
  simpa using h2

/-- **Universal Zero-Error F_2 Vector-Linear Decoding Soundness Theorem:**
    If `D * V_d = I_k` and `D * V_j = 0` for all interferers `j ∈ I` over F_2, then for
    EVERY message assignment `w : Nat → Nat → Bool` and EVERY symbol position `r < k`,
    receiver `(d, I)` recovers `w d r` with ZERO error using only the broadcast and side info! -/
theorem f2_linear_decoder_exact (m n k : Nat) (Vs : List (List (List Bool))) (D : List (List Bool))
    (d : Nat) (I : List Nat) (hd : d < m)
    (hid : isIdentityF2 n k D (getMat Vs d) = true)
    (hzero : ∀ j ∈ I, isZeroF2 n k D (getMat Vs j) = true)
    (w : Nat → Nat → Bool) (r : Nat) (hr : r < k) :
    decodeF2 m n k Vs D d I w (encodeF2 m n k Vs w) r = w d r := by
  unfold decodeF2
  have hside : ∀ t, t < n →
      xor (encodeF2 m n k Vs w t)
          (xorRange m (fun j => if decide (j = d) || decide (j ∈ I) then false
                                else xorRange k (fun c => matAt (getMat Vs j) t c && w j c))) =
      xorRange m (fun j => if decide (j = d) || decide (j ∈ I) then xorRange k (fun c => matAt (getMat Vs j) t c && w j c)
                           else false) := by
    intro t ht
    unfold encodeF2
    simp only [ht, ite_true]
    rw [← xorRange_xor]
    apply xorRange_congr m
    intro j _
    cases (decide (j = d) || decide (j ∈ I)) <;> simp
  rw [xorRange_congr n _ (fun t => matAt D r t &&
        xorRange m (fun j => if decide (j = d) || decide (j ∈ I) then xorRange k (fun c => matAt (getMat Vs j) t c && w j c) else false))
        (fun t ht => by dsimp only; rw [hside t ht])]
  rw [xorRange_congr n _ (fun t => xorRange m (fun j => matAt D r t &&
        (if decide (j = d) || decide (j ∈ I) then xorRange k (fun c => matAt (getMat Vs j) t c && w j c) else false)))
        (fun t _ => xorRange_and_left m _ _)]
  rw [xorRange_swap n m]
  have hmsg : ∀ j, j < m →
      xorRange n (fun t => matAt D r t &&
        (if decide (j = d) || decide (j ∈ I) then xorRange k (fun c => matAt (getMat Vs j) t c && w j c) else false)) =
      if j = d then w d r else false := by
    intro j _
    by_cases hjd : j = d
    · subst hjd
      simp only [ite_true, decide_true, Bool.true_or]
      rw [xorRange_congr n _ (fun t => xorRange k (fun c => (matAt D r t && matAt (getMat Vs j) t c) && w j c))
            (fun t _ => by
              rw [xorRange_and_left k]
              apply xorRange_congr k; intro c _; cases matAt D r t <;> cases matAt (getMat Vs j) t c <;> cases w j c <;> rfl)]
      rw [xorRange_swap n k]
      rw [xorRange_congr k _ (fun c => if c = r then w j r else false) (fun c hc => by
            have hmul : (xorRange n (fun t => (matAt D r t && matAt (getMat Vs j) t c) && w j c)) =
                        (matMulEntryF2 n D (getMat Vs j) r c && w j c) := by
              unfold matMulEntryF2
              rw [Bool.and_comm _ (w j c), xorRange_and_left n]
              apply xorRange_congr n; intro t _; exact Bool.and_comm _ _
            rw [hmul, isIdentityF2_sound n k D (getMat Vs j) hid r c hr hc]
            by_cases hcr : c = r
            · subst hcr; simp
            · have hrc : r ≠ c := fun h => hcr h.symm
              simp [hcr, hrc])]
      exact xorRange_single k r hr (w j r)
    · by_cases hjI : j ∈ I
      · simp only [hjd, hjI, decide_false, decide_true, Bool.false_or, ite_true, ite_false]
        rw [xorRange_congr n _ (fun t => xorRange k (fun c => (matAt D r t && matAt (getMat Vs j) t c) && w j c))
              (fun t _ => by
                rw [xorRange_and_left k]
                apply xorRange_congr k; intro c _; cases matAt D r t <;> cases matAt (getMat Vs j) t c <;> cases w j c <;> rfl)]
        rw [xorRange_swap n k]
        rw [xorRange_congr k _ (fun _ => false) (fun c hc => by
              have hmul : (xorRange n (fun t => (matAt D r t && matAt (getMat Vs j) t c) && w j c)) =
                          (matMulEntryF2 n D (getMat Vs j) r c && w j c) := by
                unfold matMulEntryF2
                rw [Bool.and_comm _ (w j c), xorRange_and_left n]
                apply xorRange_congr n; intro t _; exact Bool.and_comm _ _
              rw [hmul, isZeroF2_sound n k D (getMat Vs j) (hzero j hjI) r c hr hc]; rfl)]
        exact xorRange_zero k
      · simp [hjd, hjI, xorRange_zero]
  rw [xorRange_congr m _ (fun j => if j = d then w d r else false) hmsg]
  exact xorRange_single m d hd (w d r)

/-! ### Explicit Binary (F_2) Code Instantiations & Achievability Theorems -/

def sj6_V_F2 : List (List (List Bool)) := [
  [[false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false]],
  [[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]],
  [[true, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false]],
  [[true, false, false, false, false], [false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, true], [false, false, false, false, false]],
  [[false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]],
  [[false, true, false, false, false], [false, false, false, true, true], [true, true, false, false, false], [true, true, false, true, true], [false, false, true, false, false], [false, false, true, false, false], [true, true, false, false, false], [true, false, true, true, true], [false, false, true, false, true], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [true, false, false, false, false]]
]
def sj6_D_F2 : List (List (List Bool)) := [
  [[false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false]],
  [[false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[false, false, true, false, true, false, false, true, false, true, false, true, false], [false, false, false, false, true, false, false, true, false, true, false, true, false], [false, false, false, true, false, false, false, true, true, false, false, true, false], [false, false, true, false, false, false, false, true, false, false, false, true, false], [false, false, false, true, true, false, false, false, true, true, false, true, false]],
  [[false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, true, false], [false, false, false, false, false, false, false, true, true, true, false, false, false], [false, false, false, false, false, false, false, true, true, false, false, false, true], [false, false, false, false, false, false, false, true, false, true, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, true, true, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, true, false, false, true], [false, false, false, false, true, false, false, false, true, false, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, true, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, true, true, false, false, false, false, false, false, true, true], [false, false, true, false, true, false, false, false, false, false, false, true, true]]
]
def sj6_rx_list : List (Nat × List Nat) := [(0, [1, 3]), (0, [3, 4]), (1, [4]), (2, []), (3, []), (4, [1]), (5, [0, 2]), (5, [1, 2]), (5, [2, 3]), (5, [2, 4])]

def sj11_V_F2 : List (List (List Bool)) := [
  [[false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false]],
  [[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]],
  [[true, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false]],
  [[true, false, false, false, false], [false, false, false, false, false], [false, true, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, true, false, false], [false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, true], [false, false, false, false, false]],
  [[false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]],
  [[false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, true, false, false, false], [false, false, false, true, false], [false, false, false, false, true], [false, false, false, false, false], [true, false, false, false, false], [false, false, true, false, false]],
  [[false, false, true, true, false], [false, true, false, true, true], [true, false, false, false, true], [true, true, true, true, false], [true, false, false, false, false], [false, false, true, false, false], [true, false, true, true, false], [true, true, false, false, false], [true, false, true, false, true], [true, true, true, false, false], [true, true, true, true, false], [true, false, true, true, true], [true, false, true, false, false]],
  [[true, true, false, false, false], [false, true, false, true, true], [true, true, false, true, true], [true, false, true, true, true], [false, true, true, true, true], [false, false, true, true, true], [false, false, true, false, false], [true, false, true, false, false], [false, false, false, false, true], [true, true, false, true, false], [true, true, false, false, false], [false, false, false, true, false], [true, false, true, true, true]],
  [[true, false, false, false, false], [true, true, true, false, false], [false, false, true, false, false], [false, true, true, false, false], [false, false, true, true, false], [false, true, true, false, true], [true, true, true, false, false], [true, true, true, true, false], [true, false, false, true, true], [false, false, false, false, true], [true, true, false, false, false], [true, false, false, false, true], [true, false, false, false, true]],
  [[true, true, true, true, true], [true, true, false, false, true], [false, false, true, true, true], [false, true, true, false, true], [false, true, false, false, true], [false, false, true, true, true], [true, false, true, true, true], [true, true, false, false, true], [false, true, false, true, false], [true, false, false, true, false], [false, false, true, true, false], [true, true, false, false, false], [false, true, true, true, true]],
  [[true, true, false, true, false], [true, true, false, true, false], [false, false, true, false, false], [false, false, false, false, true], [false, true, true, false, false], [false, false, true, false, true], [true, true, false, false, true], [false, true, true, true, false], [true, true, true, false, false], [true, false, false, false, true], [false, true, false, false, true], [true, true, true, false, false], [true, true, true, false, false]]
]
def sj11_D_F2 : List (List (List Bool)) := [
  [[false, false, false, false, false, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false]],
  [[false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[false, false, false, true, true, false, false, false, true, true, false, true, false], [false, false, false, true, true, false, false, true, true, true, false, true, false], [false, false, false, true, false, false, false, true, true, false, false, true, false], [false, false, true, true, false, false, false, true, true, false, false, false, false], [false, false, true, true, true, false, false, false, true, true, false, true, false]],
  [[false, false, false, false, false, false, true, false, true, true, true, false, true], [false, false, false, false, false, false, true, false, true, true, false, false, true], [false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, true, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, true, false, false, true], [false, false, false, true, true, false, false, false, true, false, false, false, true], [false, false, false, false, true, false, false, false, true, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, true], [false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[false, false, true, false, false, false, false, false, false, false, false, true, true], [false, false, true, false, false, false, false, false, false, false, false, false, true], [false, false, false, true, true, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, true], [false, false, true, false, true, false, false, false, false, false, false, false, true]],
  [[false, false, false, false, false, false, true, false, false, false, true, false, false], [false, false, false, true, false, false, false, false, false, false, true, false, false], [false, false, false, true, true, false, false, false, false, false, true, false, false], [false, true, false, true, false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false]]
]
def sj11_rx_list : List (Nat × List Nat) := [(0, [3, 4]), (1, [4]), (2, []), (3, []), (4, [1]), (5, [1, 2]), (6, [0, 2]), (7, [1, 3]), (8, [2, 3]), (9, [2, 4]), (10, [3, 5])]

def fig8_V_F2 : List (List (List Bool)) := [
  [[false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, true]],
  [[true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, true], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, true], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, true], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false]],
  [[false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, true], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false]],
  [[false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [true, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, true]],
  [[false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [true, false, false, false, false, false, false], [false, false, false, true, false, false, false], [false, false, false, false, true, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, true, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, false, false, false, false, false], [false, false, true, false, false, false, false], [false, false, false, false, false, true, false], [false, false, false, false, false, false, true]],
  [[true, false, false, false, false, true, true], [false, false, false, false, true, true, true], [true, false, false, false, true, true, false], [true, true, true, true, false, true, false], [false, true, false, true, false, true, false], [true, true, false, true, false, true, true], [false, true, true, true, false, true, false], [false, false, false, true, true, false, false], [true, true, true, true, true, true, true], [false, false, false, false, true, true, false], [true, true, false, false, false, false, false], [true, true, true, true, true, false, false], [true, true, false, true, false, false, false], [true, true, true, false, true, true, false], [true, true, true, false, false, true, true], [true, false, true, true, false, false, true], [false, false, true, true, false, false, true], [false, true, false, true, false, true, true]],
  [[true, true, false, true, true, true, false], [false, true, false, true, false, true, false], [false, false, false, false, true, false, true], [true, true, true, false, true, false, false], [true, true, false, false, false, false, true], [true, false, false, true, false, false, false], [false, false, true, false, true, false, true], [true, true, false, false, false, false, true], [true, false, false, false, true, true, true], [true, false, false, false, true, false, false], [true, false, true, true, false, true, true], [false, true, false, true, true, false, false], [true, true, false, false, true, true, false], [false, true, true, true, true, true, true], [true, false, false, true, false, false, true], [true, false, true, true, true, true, false], [true, false, true, true, true, true, true], [true, true, false, false, false, true, false]],
  [[false, false, true, true, false, true, false], [true, true, false, false, true, false, false], [true, false, false, true, false, false, true], [false, true, false, true, false, false, false], [true, true, true, true, true, false, true], [true, true, false, false, false, false, true], [false, true, false, true, false, true, true], [true, false, false, true, true, true, true], [true, true, false, false, false, true, false], [true, false, false, true, true, true, false], [false, true, false, false, false, false, false], [true, false, false, true, false, true, true], [true, false, false, true, true, true, true], [true, false, true, false, false, false, true], [true, true, false, true, true, true, true], [false, false, false, true, false, true, false], [true, true, true, false, true, false, true], [true, true, false, true, true, false, false]],
  [[true, false, false, false, false, false, false], [true, false, false, false, false, true, false], [false, true, false, false, false, true, true], [true, false, false, true, true, false, true], [true, true, false, false, false, true, true], [true, true, false, true, false, false, true], [true, true, true, true, true, true, false], [false, true, true, true, false, true, false], [false, true, false, true, true, false, false], [false, true, true, true, true, true, false], [true, true, false, true, true, false, false], [true, true, false, true, true, true, false], [true, false, false, false, false, true, true], [true, true, true, true, false, true, true], [false, true, false, false, false, false, false], [true, false, true, false, true, true, false], [true, true, true, false, false, true, false], [false, true, false, true, false, false, false]],
  [[true, true, true, true, false, false, false], [false, false, true, true, false, true, true], [false, false, true, false, false, true, false], [true, false, true, false, true, true, true], [true, false, true, true, false, false, false], [false, false, true, true, true, true, false], [false, true, false, false, true, true, false], [true, true, true, true, false, true, true], [false, false, false, true, false, false, false], [true, true, false, false, false, true, false], [true, false, false, false, false, false, true], [false, true, false, false, false, false, false], [true, true, false, false, true, true, true], [false, true, false, true, true, true, false], [false, true, true, true, false, true, true], [true, true, false, false, true, false, false], [false, true, true, true, true, false, false], [true, true, true, false, true, true, false]]
]
def fig8_D_F2 : List (List (List Bool)) := [
  [[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false]],
  [[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false]],
  [[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false]],
  [[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]],
  [[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]],
  [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false], [false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, true]],
  [[false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, true]],
  [[false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false], [false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false]],
  [[false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true], [false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true], [false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true]],
  [[false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false], [false, false, true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, false], [false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false], [false, false, true, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false]]
]
def fig8_rx_list : List (Nat × List Nat) := [(0, [2, 3]), (1, [4, 5]), (2, []), (3, []), (4, [0, 1]), (5, [2, 3]), (6, [2]), (7, [1, 2]), (8, [1, 3]), (9, [2, 4]), (10, [3, 4]), (11, [3, 6])]

theorem checkCodeF2_sound (m n k : Nat) (Vs Ds : List (List (List Bool))) (rx : List (Nat × List Nat))
    (h : checkCodeF2 m n k Vs Ds rx = true) :
    ∀ p ∈ List.zip Ds rx,
      ∀ (w : Nat → Nat → Bool) (r : Nat), r < k →
        decodeF2 m n k Vs p.1 p.2.1 p.2.2 w (encodeF2 m n k Vs w) r = w p.2.1 r := by
  unfold checkCodeF2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, _⟩, hall⟩
  intro p hp w r hr
  have hp' := hall p hp
  rcases p with ⟨D, ⟨d, I⟩⟩
  rcases hp' with ⟨⟨hd, hid⟩, hz⟩
  exact f2_linear_decoder_exact m n k Vs D d I hd hid hz w r hr

/-- **Theorem 6a (`SJ6-GC` Exact Binary F_2 Achievability, Rate `5/13`):**
    All 10 receivers of `SJ6-GC` achieve zero-error decoding at rate `5/13` over F_2! -/
theorem sj6_gc_f2_achievability :
    ∀ p ∈ List.zip sj6_D_F2 sj6_rx_list,
      ∀ (w : Nat → Nat → Bool) (r : Nat), r < 5 →
        decodeF2 6 13 5 sj6_V_F2 p.1 p.2.1 p.2.2 w (encodeF2 6 13 5 sj6_V_F2 w) r = w p.2.1 r :=
  checkCodeF2_sound 6 13 5 sj6_V_F2 sj6_D_F2 sj6_rx_list (by decide)

/-- **Theorem 6b (`SJ11` Exact Binary F_2 Achievability, Rate `5/13`):**
    All 11 receivers of `SJ11` achieve zero-error decoding at rate `5/13` over F_2! -/
theorem sj11_f2_achievability :
    ∀ p ∈ List.zip sj11_D_F2 sj11_rx_list,
      ∀ (w : Nat → Nat → Bool) (r : Nat), r < 5 →
        decodeF2 11 13 5 sj11_V_F2 p.1 p.2.1 p.2.2 w (encodeF2 11 13 5 sj11_V_F2 w) r = w p.2.1 r :=
  checkCodeF2_sound 11 13 5 sj11_V_F2 sj11_D_F2 sj11_rx_list (by decide)

/-- **Theorem 6c (`SJ-Fig8` Exact Binary F_2 Achievability, Rate `7/18`):**
    All 12 receivers of `SJ-Fig8` achieve zero-error decoding at rate `7/18` over F_2! -/
theorem fig8_f2_achievability :
    ∀ p ∈ List.zip fig8_D_F2 fig8_rx_list,
      ∀ (w : Nat → Nat → Bool) (r : Nat), r < 7 →
        decodeF2 12 18 7 fig8_V_F2 p.1 p.2.1 p.2.2 w (encodeF2 12 18 7 fig8_V_F2 w) r = w p.2.1 r :=
  checkCodeF2_sound 12 18 7 fig8_V_F2 fig8_D_F2 fig8_rx_list (by decide)

end NonShannonIndexCoding
