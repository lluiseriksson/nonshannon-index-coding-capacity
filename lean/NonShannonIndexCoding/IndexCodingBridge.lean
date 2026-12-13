import NonShannonIndexCoding.Core

/-
  NonShannonIndexCoding.IndexCodingBridge
  Generic m-message zero-error index coding entropy model (WITHOUT assuming
  deterministic encoding) and exact proof of the conditional polymatroid
  reduction g(S) := H(X ∪ (M \ S)) - |M \ S| * u.
  Zero external imports, zero `native_decide`, zero `sorry`.
-/

namespace NonShannonIndexCoding

/-- Bitwise complement of `S` inside the `m`-bit message mask `M = 2^m - 1`. -/
def compMask (m S : Nat) : Nat := (2 ^ m - 1) ^^^ S

/-- Add the broadcast variable (bit `m`) to a message mask. -/
def withX (m S : Nat) : Nat := (1 <<< m) ||| S

/-- Textbook zero-error index coding entropy axioms on `(m + 1)` random variables:
    independent equal-entropy messages `W_0, ..., W_{m-1}` (each of entropy `u > 0`)
    and a (possibly randomized!) broadcast `X` at bit `m`.
    NOTE: `H(X | W_0, ..., W_{m-1}) = 0` is NOT assumed; all converses hold even
    for arbitrary randomized nonlinear encoders. -/
structure IndexCodingCode (m : Nat) (receivers : List (Nat × Nat)) (u : Int) (H : Nat → Int) : Prop where
  u_pos : u > 0
  H_zero : H 0 = 0
  H_msg_indep : ∀ T : Nat, T < 2 ^ m → H T = (popcountN m T : Int) * u
  H_mono : ∀ A B : Nat, (A &&& B) = A → H A ≤ H B
  H_submod : ∀ A B : Nat, H A + H B ≥ H (A ||| B) + H (A &&& B)
  H_decode : ∀ rx ∈ receivers,
    rx.1 < m → rx.2 < 2 ^ m → (rx.2 &&& (1 <<< rx.1)) = 0 →
    H (withX m (compMask m (rx.2 ||| (1 <<< rx.1)))) = H (withX m (compMask m rx.2))

/-- Composite 4-variable marginal `t ↦ H(⋃_{k ∈ t} Y_k)` induced by 4 subset masks `Y0..Y3`. -/
def marginal4 (Y0 Y1 Y2 Y3 : Nat) (H : Nat → Int) (t : Nat) : Int :=
  let m :=
    (if t &&& 1 ≠ 0 then Y0 else 0) |||
    (if t &&& 2 ≠ 0 then Y1 else 0) |||
    (if t &&& 4 ≠ 0 then Y2 else 0) |||
    (if t &&& 8 ≠ 0 then Y3 else 0)
  H m

/-- Validity of `(*)` on any 4-tuple of composite random variables built from `(W_0..W_{m-1}, X)`. -/
def SatisfiesStar (H : Nat → Int) : Prop :=
  ∀ Y0 Y1 Y2 Y3 : Nat, starIneq (marginal4 Y0 Y1 Y2 Y3 H) ≥ 0

/-- Validity of `C163` on any 4-tuple of composite random variables built from `(W_0..W_{m-1}, X)`. -/
def SatisfiesC163 (H : Nat → Int) : Prop :=
  ∀ Y0 Y1 Y2 Y3 : Nat, c163Ineq (marginal4 Y0 Y1 Y2 Y3 H) ≥ 0

/-- Validity of Ingleton's inequality on any 4-tuple (holds for every linear-encoder code). -/
def SatisfiesIngleton (H : Nat → Int) : Prop :=
  ∀ Y0 Y1 Y2 Y3 : Nat, ing4Val (marginal4 Y0 Y1 Y2 Y3 H) ≥ 0

/-- Conditional broadcast entropy `g(S) := H(X | W_{M \ S}) = H(X ∪ (M \ S)) - |M \ S| * u`. -/
def gFunc (m : Nat) (u : Int) (H : Nat → Int) (S : Nat) : Int :=
  H (withX m (compMask m S)) - (popcountN m (compMask m S) : Int) * u

/-- Extended coordinate vector `gExt m u H k`:
    for `k < 2^m`, returns `gFunc m u H k`; for `k = 2^m`, returns `H(X)`. -/
def gExt (m : Nat) (u : Int) (H : Nat → Int) (k : Nat) : Int :=
  if k < 2 ^ m then gFunc m u H k else H (1 <<< m)

/-! ### Bitmask helper lemmas (pure Init) -/

theorem testBit_one_shl (i k : Nat) : (1 <<< i).testBit k = decide (k = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = i
  · subst h; simp
  · by_cases hle : i ≤ k
    · have hpos : k - i ≥ 1 := by omega
      have h1 : (1 : Nat).testBit (k - i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 2 ^ (k - i) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hpos
        omega
      simp [h, hle, h1]
    · simp [h, hle]

theorem popcountN_zero (m : Nat) : popcountN m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [popcountN, ih]

theorem and_or_one (A B : Nat) : (A ||| B) &&& 1 = (A &&& 1) ||| (B &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and]
  cases A.testBit k <;> cases B.testBit k <;> cases (1 : Nat).testBit k <;> rfl

theorem and_and_one (A B : Nat) : (A &&& B) &&& 1 = (A &&& 1) &&& (B &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
  cases A.testBit k <;> cases B.testBit k <;> cases (1 : Nat).testBit k <;> rfl

theorem popcountN_add_bit (m S i : Nat) (hS : S < 2 ^ m) (hi : i < m)
    (hdisj : (S &&& (1 <<< i)) = 0) :
    popcountN m (S ||| (1 <<< i)) = popcountN m S + 1 := by
  induction m generalizing S i with
  | zero => omega
  | succ m ih =>
    have hS2 : S >>> 1 < 2 ^ m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      omega
    cases i with
    | zero =>
      simp only [Nat.shiftLeft_zero] at hdisj ⊢
      have hlsb : (S &&& 1) = 0 := hdisj
      have hlsb1 : ((S ||| 1) &&& 1) = 1 := by
        rw [and_or_one, hlsb]; decide
      have hsr : (S ||| 1) >>> 1 = S >>> 1 := by
        rw [Nat.shiftRight_or_distrib]; simp
      simp only [popcountN, hlsb, hlsb1, hsr]
      simp
      omega
    | succ i' =>
      have hi' : i' < m := by omega
      have hlow_zero : ((1 <<< (i' + 1)) &&& 1) = 0 := by
        have h2 : 1 <<< (i' + 1) = 2 ^ (i' + 1) := by simp [Nat.shiftLeft_eq]
        rw [h2, Nat.and_one_is_mod, Nat.pow_succ]
        omega
      have hlsb_eq : ((S ||| (1 <<< (i' + 1))) &&& 1) = (S &&& 1) := by
        rw [and_or_one, hlow_zero, Nat.or_zero]
      have hsr_sh : (1 <<< (i' + 1)) >>> 1 = 1 <<< i' := by
        simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
      have hsr_or : (S ||| (1 <<< (i' + 1))) >>> 1 = (S >>> 1) ||| (1 <<< i') := by
        rw [Nat.shiftRight_or_distrib, hsr_sh]
      have hdisj' : ((S >>> 1) &&& (1 <<< i')) = 0 := by
        have h := congrArg (· >>> 1) hdisj
        rw [Nat.shiftRight_and_distrib, hsr_sh] at h
        simpa using h
      simp only [popcountN, hlsb_eq, hsr_or]
      rw [ih (S >>> 1) i' hS2 hi' hdisj']
      omega

theorem popcountN_union_inter (m A B : Nat) :
    popcountN m A + popcountN m B = popcountN m (A ||| B) + popcountN m (A &&& B) := by
  induction m generalizing A B with
  | zero => simp [popcountN]
  | succ m ih =>
    simp only [popcountN]
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
    have hrec := ih (A >>> 1) (B >>> 1)
    have ha : (A &&& 1) = 0 ∨ (A &&& 1) = 1 := by
      rw [Nat.and_one_is_mod]; omega
    have hb : (B &&& 1) = 0 ∨ (B &&& 1) = 1 := by
      rw [Nat.and_one_is_mod]; omega
    rw [and_or_one A B, and_and_one A B]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] <;> omega

theorem compMask_lt (m S : Nat) (hS : S < 2 ^ m) : compMask m S < 2 ^ m := by
  unfold compMask
  apply Nat.xor_lt_two_pow
  · have : 2 ^ m ≥ 1 := Nat.one_le_two_pow
    omega
  · exact hS

theorem and_full_eq (m S : Nat) (hS : S < 2 ^ m) : ((2 ^ m - 1) &&& S) = S := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < m
  · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  · have hSk : S.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc S < 2 ^ m := hS
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    simp [hSk]

theorem compMask_or (m A B : Nat) (hA : A < 2 ^ m) (hB : B < 2 ^ m) :
    compMask m (A ||| B) = compMask m A &&& compMask m B := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold compMask
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor]
  by_cases hk : k < m
  · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  · have hAk : A.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega)))
    have hBk : B.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega)))
    have hFk : (2 ^ m - 1).testBit k = false := by rw [Nat.testBit_two_pow_sub_one]; simp [hk]
    simp [hAk, hBk, hFk]

theorem compMask_and (m A B : Nat) (hA : A < 2 ^ m) (hB : B < 2 ^ m) :
    compMask m (A &&& B) = compMask m A ||| compMask m B := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold compMask
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor]
  by_cases hk : k < m
  · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  · have hAk : A.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega)))
    have hBk : B.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega)))
    have hFk : (2 ^ m - 1).testBit k = false := by rw [Nat.testBit_two_pow_sub_one]; simp [hk]
    simp [hAk, hBk, hFk]

theorem withX_or (m A B : Nat) : withX m A ||| withX m B = withX m (A ||| B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold withX
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  cases ((1 <<< m).testBit k) <;> cases (A.testBit k) <;> cases (B.testBit k) <;> rfl

theorem withX_and (m A B : Nat) : withX m A &&& withX m B = withX m (A &&& B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold withX
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
  cases ((1 <<< m).testBit k) <;> cases (A.testBit k) <;> cases (B.testBit k) <;> rfl

theorem subset_of_comp (m A B : Nat) (hA : A < 2 ^ m) (hB : B < 2 ^ m) (hsub : (A &&& B) = A) :
    (compMask m B &&& compMask m A) = compMask m B := by
  have h1 : A ||| B = B := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := congrArg (fun x => x.testBit k) hsub
    simp [Nat.testBit_and, Nat.testBit_or] at hk ⊢
    cases hAk : A.testBit k <;> cases hBk : B.testBit k <;> simp_all
  rw [← h1, compMask_or m A B hA hB, Nat.and_comm (compMask m A) (compMask m B),
      Nat.and_assoc, Nat.and_self]

/-! ### Generic Reduction Lemmas from `IndexCodingCode` to `gFunc` -/

/-- (1) `g(0) ≥ 0`: holds even WITHOUT deterministic encoding! -/
theorem gFunc_zero_nonneg {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) :
    gFunc m u H 0 ≥ 0 := by
  unfold gFunc compMask withX
  have hM : 2 ^ m - 1 < 2 ^ m := by have : 2 ^ m ≥ 1 := Nat.one_le_two_pow; omega
  have hxor : (2 ^ m - 1) ^^^ 0 = 2 ^ m - 1 := Nat.xor_zero _
  rw [hxor]
  have hsub : ((2 ^ m - 1) &&& ((1 <<< m) ||| (2 ^ m - 1))) = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or]
    cases ((2 ^ m - 1).testBit k) <;> simp
  have hmono := hc.H_mono (2 ^ m - 1) ((1 <<< m) ||| (2 ^ m - 1)) hsub
  have hind := hc.H_msg_indep (2 ^ m - 1) hM
  omega

/-- (2) `g(S)` is monotone in `S` (for `S₁ ⊆ S₂ < 2^m`). -/
theorem gFunc_mono {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (S1 S2 : Nat) (h1 : S1 < 2 ^ m) (h2 : S2 < 2 ^ m)
    (hsub : (S1 &&& S2) = S1) :
    gFunc m u H S1 ≤ gFunc m u H S2 := by
  unfold gFunc
  let C1 := compMask m S1
  let C2 := compMask m S2
  have hC1 : C1 < 2 ^ m := compMask_lt m S1 h1
  have hC2 : C2 < 2 ^ m := compMask_lt m S2 h2
  have hCsub : (C2 &&& C1) = C2 := subset_of_comp m S1 S2 h1 h2 hsub
  have hor : withX m C2 ||| C1 = withX m C1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun x => x.testBit k) hCsub
    unfold withX
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
    rw [Nat.testBit_and] at hk
    cases ((1 <<< m).testBit k) <;> cases h2k : C2.testBit k <;> cases h1k : C1.testBit k <;> simp_all
  have hand : withX m C2 &&& C1 = C2 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun x => x.testBit k) hCsub
    unfold withX
    rw [Nat.testBit_and, Nat.testBit_or]
    rw [Nat.testBit_and] at hk
    by_cases hkm : k < m
    · have hx : (1 <<< m).testBit k = false := by
        rw [testBit_one_shl]; simp; omega
      rw [hx]; simp only [Bool.false_or]; exact hk
    · have hC1k : C1.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC1 (Nat.pow_le_pow_right (by decide) (by omega)))
      have hC2k : C2.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC2 (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hC1k, hC2k]
  have hsm := hc.H_submod (withX m C2) C1
  rw [hor, hand] at hsm
  have hi1 := hc.H_msg_indep C1 hC1
  have hi2 := hc.H_msg_indep C2 hC2
  dsimp only [C1, C2] at hsm hi1 hi2
  omega

/-- (3) Single-element upper increment: `g({i}) - g(0) ≤ u`. -/
theorem gFunc_bot_inc {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (i : Nat) (hi : i < m) :
    gFunc m u H 0 - gFunc m u H (1 <<< i) ≥ -u := by
  unfold gFunc
  have hbit : 1 <<< i < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hi
  have hsub_bit : ((0 : Nat) &&& (1 <<< i)) = 0 := by simp
  have hCsub : (compMask m (1 <<< i) &&& compMask m 0) = compMask m (1 <<< i) :=
    subset_of_comp m 0 (1 <<< i) (by have : 2 ^ m ≥ 1 := Nat.one_le_two_pow; omega) hbit hsub_bit
  have hXsub : (withX m (compMask m (1 <<< i)) &&& withX m (compMask m 0)) = withX m (compMask m (1 <<< i)) := by
    rw [withX_and, hCsub]
  have hmono := hc.H_mono _ _ hXsub
  have hdisj : (compMask m (1 <<< i) &&& (1 <<< i)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shl]
    by_cases hk : k = i
    · subst hk; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    · simp [hk]
  have hor_eq : compMask m (1 <<< i) ||| (1 <<< i) = compMask m 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.xor_zero, testBit_one_shl]
    by_cases hk : k = i
    · subst hk; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    · simp [hk]
  have hpop := popcountN_add_bit m (compMask m (1 <<< i)) i (compMask_lt m (1 <<< i) hbit) hi hdisj
  rw [hor_eq] at hpop
  have hpop_int : (popcountN m (compMask m 0) : Int) = (popcountN m (compMask m (1 <<< i)) : Int) + 1 := by
    omega
  have hmul : (popcountN m (compMask m 0) : Int) * u = (popcountN m (compMask m (1 <<< i)) : Int) * u + u := by
    rw [hpop_int, Int.add_mul, Int.one_mul]
  omega

/-- (4) Submodularity of `g(S)` directly from Shannon submodularity of `H`. -/
theorem gFunc_submod {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (A B : Nat) (hA : A < 2 ^ m) (hB : B < 2 ^ m) :
    gFunc m u H A + gFunc m u H B - gFunc m u H (A &&& B) - gFunc m u H (A ||| B) ≥ 0 := by
  unfold gFunc
  have hsm := hc.H_submod (withX m (compMask m A)) (withX m (compMask m B))
  rw [withX_or, withX_and, ← compMask_and m A B hA hB, ← compMask_or m A B hA hB] at hsm
  have hpop := popcountN_union_inter m (compMask m A) (compMask m B)
  rw [← compMask_and m A B hA hB, ← compMask_or m A B hA hB] at hpop
  have hpop_i :
      (popcountN m (compMask m A) : Int) + (popcountN m (compMask m B) : Int) =
      (popcountN m (compMask m (A &&& B)) : Int) + (popcountN m (compMask m (A ||| B)) : Int) := by
    omega
  have hmul :
      (popcountN m (compMask m A) : Int) * u + (popcountN m (compMask m B) : Int) * u =
      (popcountN m (compMask m (A &&& B)) : Int) * u + (popcountN m (compMask m (A ||| B)) : Int) * u := by
    rw [← Int.add_mul, ← Int.add_mul, hpop_i]
  omega

/-- (5) Exact receiver decoding equation in `g`-coordinates: `g(I ∪ {d}) - g(I) = u`. -/
theorem gFunc_decode {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (d I : Nat) (hmem : (d, I) ∈ rx)
    (hd : d < m) (hI : I < 2 ^ m) (hdisj : (I &&& (1 <<< d)) = 0) :
    gFunc m u H (I ||| (1 <<< d)) - gFunc m u H I = u := by
  unfold gFunc
  have hdec := hc.H_decode (d, I) hmem hd hI hdisj
  dsimp only at hdec
  have hId_lt : I ||| (1 <<< d) < 2 ^ m := by
    apply Nat.or_lt_two_pow hI
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hd
  have hId0 : I.testBit d = false := by
    have h := congrArg (fun x => x.testBit d) hdisj
    rw [Nat.testBit_and, testBit_one_shl] at h
    simpa using h
  have hcd_disj : (compMask m (I ||| (1 <<< d)) &&& (1 <<< d)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, testBit_one_shl]
    by_cases hk : k = d
    · subst hk; rw [Nat.testBit_two_pow_sub_one]; simp [hd]
    · simp [hk]
  have hcd_or : compMask m (I ||| (1 <<< d)) ||| (1 <<< d) = compMask m I := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold compMask
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_xor, testBit_one_shl]
    by_cases hk : k = d
    · subst hk; rw [Nat.testBit_two_pow_sub_one]; simp [hd, hId0]
    · simp [hk]
  have hpop := popcountN_add_bit m (compMask m (I ||| (1 <<< d))) d (compMask_lt m _ hId_lt) hd hcd_disj
  rw [hcd_or] at hpop
  have hpop_i : (popcountN m (compMask m I) : Int) = (popcountN m (compMask m (I ||| (1 <<< d))) : Int) + 1 := by
    omega
  have hmul : (popcountN m (compMask m I) : Int) * u = (popcountN m (compMask m (I ||| (1 <<< d))) : Int) * u + u := by
    rw [hpop_i, Int.add_mul, Int.one_mul]
  omega

/-- (6) Top value equals broadcast entropy: `g(2^m - 1) = H(X)`. -/
theorem gFunc_full_eq_HX {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (_hc : IndexCodingCode m rx u H) :
    gFunc m u H (2 ^ m - 1) = H (1 <<< m) := by
  unfold gFunc compMask withX
  rw [Nat.xor_self, Nat.or_zero, popcountN_zero]
  simp

/-- (7) Outer receiver lower bound: for any receiver `(r, I)` with `r ∉ I`, `H(X) - g(I) ≥ u`. -/
theorem gFunc_outer_rx {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (r I : Nat) (hmem : (r, I) ∈ rx)
    (hr : r < m) (hI : I < 2 ^ m) (hdisj : (I &&& (1 <<< r)) = 0) :
    H (1 <<< m) - gFunc m u H I ≥ u := by
  have hdec := gFunc_decode hc r I hmem hr hI hdisj
  have hIr_lt : I ||| (1 <<< r) < 2 ^ m := by
    apply Nat.or_lt_two_pow hI
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hr
  have hsub : ((I ||| (1 <<< r)) &&& (2 ^ m - 1)) = I ||| (1 <<< r) := by
    rw [Nat.and_comm]
    exact and_full_eq m _ hIr_lt
  have hmono := gFunc_mono hc (I ||| (1 <<< r)) (2 ^ m - 1) hIr_lt
    (by have : 2 ^ m ≥ 1 := Nat.one_le_two_pow; omega) hsub
  have hfull := gFunc_full_eq_HX hc
  omega

/-- (8) Core-to-full projection: `H(X) ≥ g(S)` for any subset `S < 2^m`. -/
theorem gFunc_le_HX {m : Nat} {rx : List (Nat × Nat)} {u : Int} {H : Nat → Int}
    (hc : IndexCodingCode m rx u H) (S : Nat) (hS : S < 2 ^ m) :
    H (1 <<< m) - gFunc m u H S ≥ 0 := by
  have hsub : (S &&& (2 ^ m - 1)) = S := by
    rw [Nat.and_comm]
    exact and_full_eq m S hS
  have hmono := gFunc_mono hc S (2 ^ m - 1) hS (by have : 2 ^ m ≥ 1 := Nat.one_le_two_pow; omega) hsub
  have hfull := gFunc_full_eq_HX hc
  omega

/-- (9) Core-subset `g`-polymatroid bridge for composite variables `Y_k := X ∪ (M \ S_k)`:
    for any nonempty 4-bit mask `t ∈ 1..15`, `⋃_{k ∈ t} Y_k = X ∪ (M \ ⋂_{k ∈ t} S_k)`. -/
def inter4 (full S0 S1 S2 S3 t : Nat) : Nat :=
  let a := if t &&& 1 ≠ 0 then S0 else full
  let b := if t &&& 2 ≠ 0 then S1 else full
  let c := if t &&& 4 ≠ 0 then S2 else full
  let d := if t &&& 8 ≠ 0 then S3 else full
  a &&& b &&& c &&& d

private theorem union_pair_withX (m A B : Nat) (hA : A < 2 ^ m) (hB : B < 2 ^ m) :
    withX m (compMask m A) ||| withX m (compMask m B) = withX m (compMask m (A &&& B)) := by
  rw [withX_or, ← compMask_and m A B hA hB]

theorem marginal4_eq_gFunc {m : Nat} (u : Int) (H : Nat → Int)
    (S0 S1 S2 S3 : Nat) (h0 : S0 < 2 ^ m) (h1 : S1 < 2 ^ m) (h2 : S2 < 2 ^ m) (h3 : S3 < 2 ^ m)
    (t : Nat) (ht1 : 1 ≤ t) (ht15 : t ≤ 15) :
    marginal4 (withX m (compMask m S0)) (withX m (compMask m S1))
              (withX m (compMask m S2)) (withX m (compMask m S3)) H t =
    gFunc m u H (inter4 (2 ^ m - 1) S0 S1 S2 S3 t) +
      (popcountN m (compMask m (inter4 (2 ^ m - 1) S0 S1 S2 S3 t)) : Int) * u := by
  unfold marginal4 gFunc inter4
  dsimp only
  have hF0 : (2 ^ m - 1) &&& S0 = S0 := and_full_eq m S0 h0
  have hF1 : (2 ^ m - 1) &&& S1 = S1 := and_full_eq m S1 h1
  have hF2 : (2 ^ m - 1) &&& S2 = S2 := and_full_eq m S2 h2
  have hF3 : (2 ^ m - 1) &&& S3 = S3 := and_full_eq m S3 h3
  have h0F : S0 &&& (2 ^ m - 1) = S0 := by rw [Nat.and_comm, hF0]
  have h1F : S1 &&& (2 ^ m - 1) = S1 := by rw [Nat.and_comm, hF1]
  have h2F : S2 &&& (2 ^ m - 1) = S2 := by rw [Nat.and_comm, hF2]
  have h3F : S3 &&& (2 ^ m - 1) = S3 := by rw [Nat.and_comm, hF3]
  have h01 : S0 &&& S1 < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left h0
  have h02 : S0 &&& S2 < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left h0
  have h12 : S1 &&& S2 < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left h1
  have h012 : S0 &&& S1 &&& S2 < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left h01
  have h01F : (S0 &&& S1) &&& (2 ^ m - 1) = S0 &&& S1 := by rw [Nat.and_comm]; exact and_full_eq m _ h01
  have h02F : (S0 &&& S2) &&& (2 ^ m - 1) = S0 &&& S2 := by rw [Nat.and_comm]; exact and_full_eq m _ h02
  have h12F : (S1 &&& S2) &&& (2 ^ m - 1) = S1 &&& S2 := by rw [Nat.and_comm]; exact and_full_eq m _ h12
  have h012F : (S0 &&& S1 &&& S2) &&& (2 ^ m - 1) = S0 &&& S1 &&& S2 := by rw [Nat.and_comm]; exact and_full_eq m _ h012
  have harg :
      ((if t &&& 1 ≠ 0 then withX m (compMask m S0) else 0) |||
       (if t &&& 2 ≠ 0 then withX m (compMask m S1) else 0) |||
       (if t &&& 4 ≠ 0 then withX m (compMask m S2) else 0) |||
       (if t &&& 8 ≠ 0 then withX m (compMask m S3) else 0)) =
      withX m (compMask m
        ((if t &&& 1 ≠ 0 then S0 else 2 ^ m - 1) &&&
         (if t &&& 2 ≠ 0 then S1 else 2 ^ m - 1) &&&
         (if t &&& 4 ≠ 0 then S2 else 2 ^ m - 1) &&&
         (if t &&& 8 ≠ 0 then S3 else 2 ^ m - 1))) := by
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
                    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change withX m (compMask m S0) ||| 0 ||| 0 ||| 0 = withX m (compMask m (S0 &&& (2 ^ m - 1) &&& (2 ^ m - 1) &&& (2 ^ m - 1)))
      rw [Nat.or_zero, Nat.or_zero, Nat.or_zero, h0F, h0F, h0F]
    · change 0 ||| withX m (compMask m S1) ||| 0 ||| 0 = withX m (compMask m ((2 ^ m - 1) &&& S1 &&& (2 ^ m - 1) &&& (2 ^ m - 1)))
      rw [Nat.zero_or, Nat.or_zero, Nat.or_zero, hF1, h1F, h1F]
    · change withX m (compMask m S0) ||| withX m (compMask m S1) ||| 0 ||| 0 = withX m (compMask m (S0 &&& S1 &&& (2 ^ m - 1) &&& (2 ^ m - 1)))
      rw [Nat.or_zero, Nat.or_zero, h01F, h01F, union_pair_withX m S0 S1 h0 h1]
    · change 0 ||| 0 ||| withX m (compMask m S2) ||| 0 = withX m (compMask m ((2 ^ m - 1) &&& (2 ^ m - 1) &&& S2 &&& (2 ^ m - 1)))
      rw [Nat.zero_or, Nat.zero_or, Nat.or_zero, Nat.and_self, hF2, h2F]
    · change withX m (compMask m S0) ||| 0 ||| withX m (compMask m S2) ||| 0 = withX m (compMask m (S0 &&& (2 ^ m - 1) &&& S2 &&& (2 ^ m - 1)))
      rw [Nat.or_zero, Nat.or_zero, h0F, h02F, union_pair_withX m S0 S2 h0 h2]
    · change 0 ||| withX m (compMask m S1) ||| withX m (compMask m S2) ||| 0 = withX m (compMask m ((2 ^ m - 1) &&& S1 &&& S2 &&& (2 ^ m - 1)))
      rw [Nat.zero_or, Nat.or_zero, hF1, h12F, union_pair_withX m S1 S2 h1 h2]
    · change withX m (compMask m S0) ||| withX m (compMask m S1) ||| withX m (compMask m S2) ||| 0 = withX m (compMask m (S0 &&& S1 &&& S2 &&& (2 ^ m - 1)))
      rw [Nat.or_zero, h012F, union_pair_withX m S0 S1 h0 h1, union_pair_withX m (S0 &&& S1) S2 h01 h2]
    · change 0 ||| 0 ||| 0 ||| withX m (compMask m S3) = withX m (compMask m ((2 ^ m - 1) &&& (2 ^ m - 1) &&& (2 ^ m - 1) &&& S3))
      rw [Nat.zero_or, Nat.zero_or, Nat.zero_or, Nat.and_self, Nat.and_self, hF3]
    · change withX m (compMask m S0) ||| 0 ||| 0 ||| withX m (compMask m S3) = withX m (compMask m (S0 &&& (2 ^ m - 1) &&& (2 ^ m - 1) &&& S3))
      rw [Nat.or_zero, Nat.or_zero, h0F, h0F, union_pair_withX m S0 S3 h0 h3]
    · change 0 ||| withX m (compMask m S1) ||| 0 ||| withX m (compMask m S3) = withX m (compMask m ((2 ^ m - 1) &&& S1 &&& (2 ^ m - 1) &&& S3))
      rw [Nat.zero_or, Nat.or_zero, hF1, h1F, union_pair_withX m S1 S3 h1 h3]
    · change withX m (compMask m S0) ||| withX m (compMask m S1) ||| 0 ||| withX m (compMask m S3) = withX m (compMask m (S0 &&& S1 &&& (2 ^ m - 1) &&& S3))
      rw [Nat.or_zero, h01F, union_pair_withX m S0 S1 h0 h1, union_pair_withX m (S0 &&& S1) S3 h01 h3]
    · change 0 ||| 0 ||| withX m (compMask m S2) ||| withX m (compMask m S3) = withX m (compMask m ((2 ^ m - 1) &&& (2 ^ m - 1) &&& S2 &&& S3))
      rw [Nat.zero_or, Nat.zero_or, Nat.and_self, hF2, union_pair_withX m S2 S3 h2 h3]
    · change withX m (compMask m S0) ||| 0 ||| withX m (compMask m S2) ||| withX m (compMask m S3) = withX m (compMask m (S0 &&& (2 ^ m - 1) &&& S2 &&& S3))
      rw [Nat.or_zero, h0F, union_pair_withX m S0 S2 h0 h2, union_pair_withX m (S0 &&& S2) S3 h02 h3]
    · change 0 ||| withX m (compMask m S1) ||| withX m (compMask m S2) ||| withX m (compMask m S3) = withX m (compMask m ((2 ^ m - 1) &&& S1 &&& S2 &&& S3))
      rw [Nat.zero_or, hF1, union_pair_withX m S1 S2 h1 h2, union_pair_withX m (S1 &&& S2) S3 h12 h3]
    · change withX m (compMask m S0) ||| withX m (compMask m S1) ||| withX m (compMask m S2) ||| withX m (compMask m S3) = withX m (compMask m (S0 &&& S1 &&& S2 &&& S3))
      rw [union_pair_withX m S0 S1 h0 h1, union_pair_withX m (S0 &&& S1) S2 h01 h2,
          union_pair_withX m (S0 &&& S1 &&& S2) S3 h012 h3]
  rw [harg]
  omega

end NonShannonIndexCoding
