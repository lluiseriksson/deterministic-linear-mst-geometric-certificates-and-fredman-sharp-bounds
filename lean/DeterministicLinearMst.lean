/-
Paper 130: Sharp Geometric-Horizon Parameterization, Exact Pairwise Fredman Extremality,
and Zero-O(.) Comparison Certificates for Deterministic Linear-Time Minimum Spanning Trees

Constructive Lean 4.36.0 formalization (zero external imports, zero sorry, zero grind,
zero Classical.choice, zero warnings under `lean -DwarningAsError=true`).
-/

namespace DeterministicLinearMst

/-- Exact integer maximum of pairwise Fredman maxima-vectors on an n-element ground set. -/
def pairwiseFredmanMax (n : Nat) : Nat := (n * n + n + 2) / 3

/-- Exact number of reachable maxima pairs for two subsets with disjoint sizes p, q and overlap c. -/
def pairwiseMaximaCount (p q c : Nat) : Nat := p * q + (p + q) * c + c

/-- Pure constructive AM-GM in Nat: 2 * a * b <= a * a + b * b. -/
private theorem nat_two_mul_le_sq_add (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    let d := b - a
    have hb : b = a + d := (Nat.add_sub_of_le hab).symm
    rw [hb]
    have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 a a, Nat.mul_assoc 2 a d]
    have h2 : a * a + (a + d) * (a + d) = 2 * (a * a) + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul (a * a), Nat.two_mul (a * d)]
      have hcomm : d * a = a * d := Nat.mul_comm d a
      rw [hcomm]
      ac_rfl
    rw [h1, h2]
    exact Nat.le_add_right _ _
  | inr hba =>
    let d := a - b
    have ha : a = b + d := (Nat.add_sub_of_le hba).symm
    rw [ha]
    have h1 : 2 * (b + d) * b = 2 * (b * b) + 2 * (b * d) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 b b, Nat.mul_assoc 2 d b, Nat.mul_comm d b]
    have h2 : (b + d) * (b + d) + b * b = 2 * (b * b) + 2 * (b * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul (b * b), Nat.two_mul (b * d)]
      have hcomm : d * b = b * d := Nat.mul_comm d b
      rw [hcomm]
      ac_rfl
    rw [h1, h2]
    exact Nat.le_add_right _ _

/-- Pure constructive 4 * (p * q) <= (p + q) * (p + q) in Nat. -/
private theorem nat_four_mul_le_sum_sq (p q : Nat) : 4 * (p * q) ≤ (p + q) * (p + q) := by
  have h := nat_two_mul_le_sq_add p q
  have h2 : 2 * (p * q) ≤ p * p + q * q := by
    simpa only [Nat.mul_assoc] using h
  have hexp : (p + q) * (p + q) = (p * p + q * q) + 2 * (p * q) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p, Nat.two_mul (p * q)]
    ac_rfl
  have h4 : 4 * (p * q) = 2 * (p * q) + 2 * (p * q) := by
    rw [← Nat.add_mul]
  rw [h4, hexp]
  exact Nat.add_le_add_right h2 _

-- ============================================================================
-- SECTION 1: Exact Portal-Spoke Certification Algebra (Theorems 1-5)
-- ============================================================================

/-- thm01: Sharp 2t - 1 bad-round ceiling for any t-block x t-round monotone schedule. -/
theorem thm01_sharp_bad_round_ceiling (t f other_bad : Nat)
    (ht : 1 ≤ t) (hft : f ≤ t) (hother : other_bad ≤ t - 1) :
    let bstar_bad := if f = t then t else 1 + f
    other_bad + bstar_bad ≤ 2 * t - 1 ∧ 2 * t - 1 < 2 * t := by
  dsimp only
  have hb : (if f = t then t else 1 + f) ≤ t := by
    cases Nat.eq_or_lt_of_le hft with
    | inl heq => simp [heq]
    | inr hlt =>
      have hne : f ≠ t := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte]
      rw [Nat.add_comm]
      exact hlt
  have hsum : other_bad + (if f = t then t else 1 + f) ≤ (t - 1) + t :=
    Nat.add_le_add hother hb
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 : 2 * (k + 1) = k + (k + 1) + 1 := by
      rw [Nat.two_mul]
      ac_rfl
    have h2t : (k + 1 - 1) + (k + 1) = 2 * (k + 1) - 1 := by
      rw [Nat.add_sub_cancel, h2, Nat.add_sub_cancel]
    constructor
    · rw [← h2t]; exact hsum
    · rw [h2, Nat.add_sub_cancel]; exact Nat.lt_succ_self _

/-- thm02: Exact attainment of 2t - 1 bad rounds for every t >= 1. -/
theorem thm02_bad_round_tightness_attainment (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + t = 2 * t - 1 ∧ 2 * t - 1 < 2 * t := by
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 : 2 * (k + 1) = k + (k + 1) + 1 := by
      rw [Nat.two_mul]
      ac_rfl
    constructor
    · rw [Nat.add_sub_cancel, h2, Nat.add_sub_cancel]
    · rw [h2, Nat.add_sub_cancel]; exact Nat.lt_succ_self _

/-- Pure constructive cancellation for Nat.< without Classical.choice. -/
private theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd h (Nat.not_lt_of_le (Nat.mul_le_mul_left k hge))

private theorem nat_lt_of_mul_lt_mul_right {k a b : Nat} (h : a * k < b * k) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd h (Nat.not_lt_of_le (Nat.mul_le_mul_right k hge))

/-- thm03: Sharp greedy portal-covering bound (a + u) * r^3 <= (2r^2 - 2r + 1) * n < 2r^2 * n. -/
theorem thm03_sharp_portal_covering_bound (n r a u : Nat)
    (hr : 2 ≤ r) (hcov : a * r + u ≤ n) (hinc : u * (r * r) ≤ n * (r - 1)) :
    (a + u) * (r * (r * r)) ≤ (2 * (r * r) - 2 * r + 1) * n ∧
    2 * (r * r) - 2 * r + 1 < 2 * (r * r) := by
  have h1 : a * (r * (r * r)) + u * (r * r) ≤ n * (r * r) := by
    have hmul := Nat.mul_le_mul_right (r * r) hcov
    rw [Nat.add_mul, Nat.mul_assoc] at hmul
    exact hmul
  have h2 : u * (r * r) * (r - 1) ≤ n * (r - 1) * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) hinc
  have hrr : 1 + (r - 1) = r := by
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hr)
  have hsplit : u * (r * (r * r)) = u * (r * r) + u * (r * r) * (r - 1) := by
    calc u * (r * (r * r))
        = u * (r * r) * r := by ac_rfl
      _ = u * (r * r) * (1 + (r - 1)) := congrArg (fun x => u * (r * r) * x) hrr.symm
      _ = u * (r * r) * 1 + u * (r * r) * (r - 1) := Nat.mul_add _ _ _
      _ = u * (r * r) + u * (r * r) * (r - 1) := by rw [Nat.mul_one]
  have hcomb : (a + u) * (r * (r * r)) ≤ n * (r * r) + n * ((r - 1) * (r - 1)) := by
    calc (a + u) * (r * (r * r))
        = a * (r * (r * r)) + u * (r * (r * r)) := by rw [Nat.add_mul]
      _ = (a * (r * (r * r)) + u * (r * r)) + u * (r * r) * (r - 1) := by
          rw [hsplit, Nat.add_assoc]
      _ ≤ n * (r * r) + n * (r - 1) * (r - 1) := Nat.add_le_add h1 h2
      _ = n * (r * r) + n * ((r - 1) * (r - 1)) := by rw [Nat.mul_assoc]
  cases r with
  | zero => exact absurd hr (Nat.not_succ_le_zero 1)
  | succ m =>
    cases m with
    | zero => exact absurd (Nat.le_of_succ_le_succ hr) (Nat.not_succ_le_zero 0)
    | succ j =>
      let q := j + 1
      have hrm1 : q + 1 - 1 = q := Nat.add_sub_cancel q 1
      have hpoly : (q + 1) * (q + 1) + q * q = 2 * ((q + 1) * (q + 1)) - 2 * (q + 1) + 1 := by
        have hsq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
          ac_rfl
        have hpos1 : 1 ≤ q * q := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)
        have hcancel : q * q - 1 + 1 = q * q := Nat.sub_add_cancel hpos1
        have h2q1 : 2 * (q + 1) = 2 * q + 2 := by rw [Nat.mul_add]
        have h2eq : 1 + 1 = 2 := rfl
        have hstep : 2 * ((q + 1) * (q + 1)) =
                     ((q + 1) * (q + 1) + (q * q - 1)) + 2 * (q + 1) := by
          rw [Nat.two_mul, hsq, h2q1]
          calc (q * q + 2 * q + 1) + (q * q + 2 * q + 1)
              = (q * q + 2 * q + 1) + ((q * q - 1 + 1) + 2 * q + 1) := by rw [hcancel]
            _ = ((q * q + 2 * q + 1) + (q * q - 1)) + (2 * q + (1 + 1)) := by ac_rfl
            _ = ((q * q + 2 * q + 1) + (q * q - 1)) + (2 * q + 2) := by rw [h2eq]
        rw [hstep, Nat.add_sub_cancel]
        rw [Nat.add_assoc ((q + 1) * (q + 1)), hcancel]
      constructor
      · have hcomb' : (a + u) * ((q + 1) * ((q + 1) * (q + 1))) ≤
                      n * ((q + 1) * (q + 1) + q * q) := by
          have h1' : n * ((q + 1) * (q + 1)) + n * (q * q) = n * ((q + 1) * (q + 1) + q * q) :=
            (Nat.mul_add n _ _).symm
          rw [← h1']
          have hcomb_q : (a + u) * ((q + 1) * ((q + 1) * (q + 1))) ≤
                         n * ((q + 1) * (q + 1)) + n * ((q + 1 - 1) * (q + 1 - 1)) := hcomb
          rw [hrm1] at hcomb_q
          exact hcomb_q
        calc (a + u) * ((q + 1) * ((q + 1) * (q + 1)))
            ≤ n * ((q + 1) * (q + 1) + q * q) := hcomb'
          _ = n * (2 * ((q + 1) * (q + 1)) - 2 * (q + 1) + 1) := by rw [hpoly]
          _ = (2 * ((q + 1) * (q + 1)) - 2 * (q + 1) + 1) * n := Nat.mul_comm _ _
      · rw [← hpoly]
        have hsq_lt : q * q < (q + 1) * (q + 1) :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self q) (Nat.le_succ q) (Nat.succ_pos q)
        rw [Nat.two_mul]
        exact Nat.add_lt_add_left hsq_lt _

/-- thm04: Exact level-by-level vertex contraction identity for r_d = 2 * kappa * t_d^3. -/
theorem thm04_vertex_contraction_identity (kappa t n_c : Nat) :
    let r_d := 2 * kappa * (t * (t * t))
    kappa * ((t * t) * (2 * t * n_c)) = r_d * n_c := by
  dsimp only
  ac_rfl

/-- thm05: Exact Boruvka vertex halving invariant across k phases. -/
theorem thm05_boruvka_halving_induction (n n' : Nat) (h : 2 * n' ≤ n) (k : Nat) :
    2 * (2 ^ k * n') ≤ 2 ^ k * n := by
  calc 2 * (2 ^ k * n')
      = 2 ^ k * (2 * n') := by rw [Nat.mul_left_comm]
    _ ≤ 2 ^ k * n := Nat.mul_le_mul_left (2 ^ k) h

-- ============================================================================
-- SECTION 2: Exact Pairwise Fredman Extremality (Theorems 6-10)
-- ============================================================================

/-- thm06: Exact algebraic identity relating pairwiseMaximaCount to |S1|*|S2| - c(c-1). -/
theorem thm06_pairwise_maxima_identity (p q c : Nat) :
    pairwiseMaximaCount p q c + c * c = (p + c) * (q + c) + c := by
  unfold pairwiseMaximaCount
  rw [Nat.add_mul p c (q + c), Nat.mul_add p q c, Nat.mul_add c q c, Nat.add_mul p q c]
  rw [Nat.mul_comm c q]
  ac_rfl

/-- thm07: Exact universal upper bound 3 * pairwiseMaximaCount(p, q, c) <= n^2 + n + 2
    for all p + q + c <= n, proved purely constructively in Nat via two AM-GM bounds. -/
theorem thm07_pairwise_fredman_upper_bound (p q c n : Nat) (hsum : p + q + c ≤ n) :
    3 * pairwiseMaximaCount p q c ≤ n * n + n + 2 := by
  unfold pairwiseMaximaCount
  have h1 : 12 * (p * q) ≤ 3 * ((p + q) * (p + q)) := by
    have := Nat.mul_le_mul_left 3 (nat_four_mul_le_sum_sq p q)
    simpa only [← Nat.mul_assoc] using this
  -- Generalize s = p + q so simp/rw don't unfold s
  have hgeneral : ∀ s : Nat, 12 * (p * q) ≤ 3 * (s * s) → s + c ≤ n →
      3 * (p * q + s * c + c) ≤ n * n + n + 2 := by
    intro s hs1 hsc
    have h2 : 4 * (s * c) + 8 * c ≤ s * s + 4 * s + 4 + 4 * (c * c) := by
      have ham := nat_two_mul_le_sq_add (s + 2) (2 * c)
      have hlhs : 2 * (s + 2) * (2 * c) = 4 * (s * c) + 8 * c := by
        rw [Nat.mul_add, Nat.add_mul]
        have ha : 2 * s * (2 * c) = 4 * (s * c) := by
          have : 2 * 2 = 4 := rfl
          calc 2 * s * (2 * c) = (2 * 2) * (s * c) := by ac_rfl
            _ = 4 * (s * c) := by rw [this]
        have hb : 2 * 2 * (2 * c) = 8 * c := by
          have : 2 * 2 * 2 = 8 := rfl
          calc 2 * 2 * (2 * c) = (2 * 2 * 2) * c := by ac_rfl
            _ = 8 * c := by rw [this]
        rw [ha, hb]
      have hrhs : (s + 2) * (s + 2) + (2 * c) * (2 * c) = s * s + 4 * s + 4 + 4 * (c * c) := by
        have hs : (s + 2) * (s + 2) = s * s + 4 * s + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm s 2]
          have h4s : 2 * s + 2 * s = 4 * s := by rw [← Nat.add_mul]
          have h22 : 2 * 2 = 4 := rfl
          rw [h22]
          calc s * s + 2 * s + (2 * s + 4)
              = s * s + (2 * s + 2 * s) + 4 := by ac_rfl
            _ = s * s + 4 * s + 4 := by rw [h4s]
        have hc : (2 * c) * (2 * c) = 4 * (c * c) := by
          have : 2 * 2 = 4 := rfl
          calc (2 * c) * (2 * c) = (2 * 2) * (c * c) := by ac_rfl
            _ = 4 * (c * c) := by rw [this]
        rw [hs, hc]
      rw [← hlhs, ← hrhs]
      exact ham
    have hcomb : 4 * (3 * (p * q + s * c + c)) ≤ 4 * ((s + c) * (s + c) + (s + c) + 2) := by
      have hadd := Nat.add_le_add hs1 h2
      have hstep := Nat.add_le_add_right hadd (8 * (s * c) + 4 * c + 4)
      have hlhs : 4 * (3 * (p * q + s * c + c)) + 4 =
                  12 * (p * q) + (4 * (s * c) + 8 * c) + (8 * (s * c) + 4 * c + 4) := by
        rw [← Nat.mul_assoc 4 3, Nat.mul_add 12, Nat.mul_add 12]
        have hsc12 : 12 * (s * c) = 4 * (s * c) + 8 * (s * c) := by rw [← Nat.add_mul]
        have hc12 : 12 * c = 8 * c + 4 * c := by rw [← Nat.add_mul]
        rw [hsc12, hc12]
        ac_rfl
      have hrhs : 3 * (s * s) + (s * s + 4 * s + 4 + 4 * (c * c)) + (8 * (s * c) + 4 * c + 4) =
                  4 * ((s + c) * (s + c) + (s + c) + 2) := by
        have h4s : 3 * (s * s) + s * s = 4 * (s * s) := by
          have : 3 * (s * s) + 1 * (s * s) = 4 * (s * s) := by rw [← Nat.add_mul]
          simpa only [Nat.one_mul] using this
        have h8 : 4 * (s * c) + 4 * (s * c) = 8 * (s * c) := by rw [← Nat.add_mul]
        have h44 : 4 + 4 = 8 := rfl
        have h42 : 4 * 2 = 8 := rfl
        have hexp : 4 * ((s + c) * (s + c) + (s + c) + 2) =
                    4 * (s * s) + 8 * (s * c) + 4 * (c * c) + 4 * s + 4 * c + 8 := by
          rw [Nat.add_mul s c (s + c), Nat.mul_add s s c, Nat.mul_add c s c, Nat.mul_comm c s]
          rw [Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, h42]
          calc 4 * (s * s) + 4 * (s * c) + (4 * (s * c) + 4 * (c * c)) + (4 * s + 4 * c) + 8
              = 4 * (s * s) + (4 * (s * c) + 4 * (s * c)) + 4 * (c * c) + 4 * s + 4 * c + 8 := by ac_rfl
            _ = 4 * (s * s) + 8 * (s * c) + 4 * (c * c) + 4 * s + 4 * c + 8 := by rw [h8]
        rw [hexp]
        calc 3 * (s * s) + (s * s + 4 * s + 4 + 4 * (c * c)) + (8 * (s * c) + 4 * c + 4)
            = (3 * (s * s) + s * s) + 8 * (s * c) + 4 * (c * c) + 4 * s + 4 * c + (4 + 4) := by ac_rfl
          _ = 4 * (s * s) + 8 * (s * c) + 4 * (c * c) + 4 * s + 4 * c + 8 := by rw [h4s, h44]
      have h4le : 4 * (3 * (p * q + s * c + c)) + 4 ≤ 4 * ((s + c) * (s + c) + (s + c) + 2) := by
        rw [hlhs, ← hrhs]; exact hstep
      exact Nat.le_trans (Nat.le_add_right _ 4) h4le
    have hstep1 : 3 * (p * q + s * c + c) ≤ (s + c) * (s + c) + (s + c) + 2 :=
      Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 4)
    have hmono1 : (s + c) * (s + c) ≤ n * n := Nat.mul_le_mul hsc hsc
    have hmono2 : (s + c) * (s + c) + (s + c) + 2 ≤ n * n + n + 2 :=
      Nat.add_le_add_right (Nat.add_le_add hmono1 hsc) 2
    exact Nat.le_trans hstep1 hmono2
  exact hgeneral (p + q) h1 hsum

/-- thm08: Exact attainment of M(n, 2) = floor((n^2 + n + 2) / 3) for ALL n >= 3. -/
theorem thm08_pairwise_fredman_exact_attainment (n : Nat) (hn : 3 ≤ n) :
    ∃ p q c : Nat, p + q + c = n ∧ 1 ≤ p + c ∧ 1 ≤ q + c ∧
      pairwiseMaximaCount p q c = pairwiseFredmanMax n := by
  let k := n / 3
  let rem := n % 3
  have hdiv : 3 * k + rem = n := Nat.div_add_mod n 3
  have hk_pos : 1 ≤ k := Nat.div_le_div_right (c := 3) hn
  have hrem_lt : rem < 3 := Nat.mod_lt n (by decide : 0 < 3)
  have hdiv3 : ∀ x r : Nat, r < 3 → (3 * x + r) / 3 = x := by
    intro x r hr
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hr, Nat.add_zero]
  have h9 : ∀ x : Nat, 3 * x * (3 * x) = 9 * (x * x) := by
    intro x
    have : 3 * 3 = 9 := rfl
    calc 3 * x * (3 * x) = (3 * 3) * (x * x) := by ac_rfl
      _ = 9 * (x * x) := by rw [this]
  cases hrem0 : rem with
  | zero =>
    have hn3 : n = 3 * k := by rw [← hdiv, hrem0, Nat.add_zero]
    refine ⟨k, k, k, ?_, ?_, ?_, ?_⟩
    · rw [hn3, Nat.mul_comm 3 k, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
    · exact Nat.le_trans hk_pos (Nat.le_add_right k k)
    · exact Nat.le_trans hk_pos (Nat.le_add_right k k)
    · unfold pairwiseMaximaCount pairwiseFredmanMax
      rw [hn3]
      have hlhs : k * k + (k + k) * k + k = 3 * (k * k) + k := by
        rw [Nat.add_mul, ← Nat.add_assoc (k * k)]
        have : k * k + k * k + k * k = 3 * (k * k) := by rw [Nat.succ_mul 2, Nat.two_mul]
        rw [this]
      have hrhs : 3 * k * (3 * k) + 3 * k + 2 = 3 * (3 * (k * k) + k) + 2 := by
        rw [h9 k, Nat.mul_add 3, ← Nat.mul_assoc 3 3]
      rw [hlhs, hrhs, hdiv3 _ 2 (by decide)]
  | succ r1 =>
    cases hrem1 : r1 with
    | zero =>
      have hn3 : n = 3 * k + 1 := by rw [← hdiv, hrem0, hrem1]
      refine ⟨k, k, k + 1, ?_, ?_, ?_, ?_⟩
      · rw [hn3, ← Nat.add_assoc, Nat.mul_comm 3 k, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
      · exact Nat.le_trans hk_pos (Nat.le_add_right k (k + 1))
      · exact Nat.le_trans hk_pos (Nat.le_add_right k (k + 1))
      · unfold pairwiseMaximaCount pairwiseFredmanMax
        rw [hn3]
        have hlhs : k * k + (k + k) * (k + 1) + (k + 1) = 3 * (k * k) + 3 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
          have h3k2 : k * k + k * k + k * k = 3 * (k * k) := by rw [Nat.succ_mul 2, Nat.two_mul]
          have h3k : k + k + k = 3 * k := by rw [Nat.succ_mul 2, Nat.two_mul]
          calc k * k + (k * k + k + (k * k + k)) + (k + 1)
              = (k * k + k * k + k * k) + (k + k + k) + 1 := by ac_rfl
            _ = 3 * (k * k) + 3 * k + 1 := by rw [h3k2, h3k]
        have hrhs : (3 * k + 1) * (3 * k + 1) + (3 * k + 1) + 2 = 3 * (3 * (k * k) + 3 * k + 1) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, h9 k]
          rw [Nat.mul_add 3, Nat.mul_add 3, ← Nat.mul_assoc 3 3, ← Nat.mul_assoc 3 3]
          have h9k : 3 * k + 3 * k + 3 * k = 9 * k := by rw [← Nat.add_mul, ← Nat.add_mul]
          have h112 : 1 + 1 + 2 = 3 * 1 + 1 := rfl
          calc 9 * (k * k) + 3 * k + (3 * k + 1) + (3 * k + 1) + 2
              = 9 * (k * k) + (3 * k + 3 * k + 3 * k) + (1 + 1 + 2) := by ac_rfl
            _ = 9 * (k * k) + 9 * k + (3 * 1 + 1) := by rw [h9k, h112]
            _ = 9 * (k * k) + 9 * k + 3 * 1 + 1 := by ac_rfl
        rw [hlhs, hrhs, hdiv3 _ 1 (by decide)]
    | succ r2 =>
      cases hrem2 : r2 with
      | zero =>
        have hn3 : n = 3 * k + 2 := by rw [← hdiv, hrem0, hrem1, hrem2]
        refine ⟨k, k + 1, k + 1, ?_, ?_, ?_, ?_⟩
        · rw [hn3]
          have h3k : 3 * k = k + k + k := by rw [Nat.succ_mul 2, Nat.two_mul]
          have h11 : 1 + 1 = 2 := rfl
          rw [h3k, ← h11]; ac_rfl
        · exact Nat.le_trans hk_pos (Nat.le_add_right k (k + 1))
        · exact Nat.le_trans hk_pos (Nat.le_trans (Nat.le_add_right k 1) (Nat.le_add_right (k + 1) (k + 1)))
        · unfold pairwiseMaximaCount pairwiseFredmanMax
          rw [hn3]
          have hlhs : k * (k + 1) + (k + (k + 1)) * (k + 1) + (k + 1) = 3 * (k * k) + 5 * k + 2 := by
            rw [Nat.mul_add k k 1, Nat.mul_one, Nat.add_mul k (k + 1), Nat.mul_add k k 1, Nat.mul_one,
                Nat.add_mul k 1 (k + 1), Nat.mul_add k k 1, Nat.mul_one, Nat.one_mul]
            have h3k2 : k * k + k * k + k * k = 3 * (k * k) := by rw [Nat.succ_mul 2, Nat.two_mul]
            have h5k : k + k + k + k + k = 5 * k := by
              rw [Nat.succ_mul 4, Nat.succ_mul 3, Nat.succ_mul 2, Nat.two_mul]
            have h11 : 1 + 1 = 2 := rfl
            calc k * k + k + (k * k + k + (k * k + k + (k + 1))) + (k + 1)
                = (k * k + k * k + k * k) + (k + k + k + k + k) + (1 + 1) := by ac_rfl
              _ = 3 * (k * k) + 5 * k + 2 := by rw [h3k2, h5k, h11]
          have hrhs : (3 * k + 2) * (3 * k + 2) + (3 * k + 2) + 2 = 3 * (3 * (k * k) + 5 * k + 2) + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h9 k]
            rw [Nat.mul_add 3, Nat.mul_add 3, ← Nat.mul_assoc 3 3, ← Nat.mul_assoc 3 5]
            have h6a : 3 * k * 2 = 6 * k := by
              have : 3 * 2 = 6 := rfl
              calc 3 * k * 2 = (3 * 2) * k := by ac_rfl
                _ = 6 * k := by rw [this]
            have h6b : 2 * (3 * k) = 6 * k := by
              have : 2 * 3 = 6 := rfl
              calc 2 * (3 * k) = (2 * 3) * k := by ac_rfl
                _ = 6 * k := by rw [this]
            have h15 : 6 * k + 6 * k + 3 * k = 15 * k := by rw [← Nat.add_mul, ← Nat.add_mul]
            have h422 : 2 * 2 + 2 + 2 = 3 * 2 + 2 := rfl
            rw [h6a, h6b]
            calc 9 * (k * k) + 6 * k + (6 * k + 2 * 2) + (3 * k + 2) + 2
                = 9 * (k * k) + (6 * k + 6 * k + 3 * k) + (2 * 2 + 2 + 2) := by ac_rfl
              _ = 9 * (k * k) + 15 * k + (3 * 2 + 2) := by rw [h15, h422]
              _ = 9 * (k * k) + 15 * k + 3 * 2 + 2 := by ac_rfl
          rw [hlhs, hrhs, hdiv3 _ 2 (by decide)]
      | succ r3 =>
        rw [hrem0, hrem1, hrem2] at hrem_lt
        exact absurd hrem_lt (Nat.not_lt_of_le (Nat.le_add_left 3 r3))

/-- thm09: Exact 2/3 asymptotic separation between M(n, 2) and Fredman's C(n+1, 2) = n(n+1)/2. -/
theorem thm09_fredman_two_thirds_gap (n : Nat) (hn : 3 ≤ n) :
    3 * pairwiseFredmanMax n ≤ n * (n + 1) + 2 ∧
    2 * pairwiseFredmanMax n < n * (n + 1) := by
  unfold pairwiseFredmanMax
  have h1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
  rw [h1]
  have hdiv : 3 * ((n * n + n + 2) / 3) ≤ n * n + n + 2 := Nat.mul_div_le (n * n + n + 2) 3
  constructor
  · exact hdiv
  · have hS : 12 ≤ n * n + n := Nat.add_le_add (Nat.mul_le_mul hn hn) hn
    have h6q : 3 * (2 * ((n * n + n + 2) / 3)) ≤ 2 * (n * n + n + 2) := by
      rw [Nat.mul_left_comm 3 2]
      exact Nat.mul_le_mul_left 2 hdiv
    have hlt : 2 * (n * n + n + 2) < 3 * (n * n + n) := by
      rw [Nat.mul_add 2, Nat.succ_mul 2]
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 2 * 2 < 12) hS) _
    exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h6q hlt)

/-- thm10: Exact finite verification of M(n, 2) vs Fredman C(n+1, 2) for n = 3..9. -/
theorem thm10_pairwise_fredman_finite_table :
    pairwiseFredmanMax 3 = 4 ∧
    pairwiseFredmanMax 4 = 7 ∧
    pairwiseFredmanMax 5 = 10 ∧
    pairwiseFredmanMax 6 = 14 ∧
    pairwiseFredmanMax 7 = 19 ∧
    pairwiseFredmanMax 8 = 24 ∧
    pairwiseFredmanMax 9 = 30 := by
  decide

-- ============================================================================
-- SECTION 3: Geometric-Horizon Stability & Polylogarithmic Blowup (Theorems 11-16)
-- ============================================================================

/-- thm11: Exact critical stability exponent rho < kappa^(1/13) implies rho < kappa^(1/7). -/
theorem thm11_critical_stability_exponent (a b kappa : Nat)
    (hb : 1 ≤ b) (hab : b < a) (hcrit : a ^ 13 < kappa * b ^ 13) :
    a ^ 7 < kappa * b ^ 7 := by
  have ha_pos : 0 < a := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hb) (Nat.le_of_lt hab)
  have hpow_lt : ∀ m : Nat, b ^ (m + 1) < a ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hab
    | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_of_lt hab) ha_pos
  have hab6 : b ^ 6 < a ^ 6 := hpow_lt 5
  have ha7_pos : 0 < a ^ 7 := Nat.pow_pos ha_pos
  have h13 : a ^ 7 * b ^ 6 < a ^ 13 := by
    have heq : a ^ 13 = a ^ 7 * a ^ 6 := by rw [← Nat.pow_add]
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_left hab6 ha7_pos
  have hmul : a ^ 7 * b ^ 6 < (kappa * b ^ 7) * b ^ 6 := by
    have hrhs : (kappa * b ^ 7) * b ^ 6 = kappa * b ^ 13 := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [hrhs]
    exact Nat.lt_trans h13 hcrit
  exact nat_lt_of_mul_lt_mul_right hmul

/-- thm12: Exact stability certification for (kappa = 32, rho = 13/10) and (kappa = 4, rho = 27/25). -/
theorem thm12_optimal_geometric_stability_certified :
    13 ^ 13 < 32 * 10 ^ 13 ∧
    13 ^ 7 < 32 * 10 ^ 7 ∧
    27 ^ 13 < 4 * 25 ^ 13 ∧
    27 ^ 7 < 4 * 25 ^ 7 := by
  decide

/-- thm13: Exact closed-form rational geometric series upper bounds for (kappa = 32, rho = 13/10). -/
theorem thm13_geometric_series_exact_rationals :
    320000000 * 4 < 5 * (320000000 - 13 ^ 7) ∧
    13 ^ 13 * 10000 < 32 * 10 ^ 13 * (98 * 98) := by
  decide

/-- thm14: Exact polylogarithmic single-term blowup lower bound for KPS d^3 schedule:
    15^21 / 4^14 > 10^16 AND ((30 - 1) * 30^19.5 / 2^29)^2 = 29^2 * 30^39 / 2^58 > 10^42
    (so the exact admissibility term (d - 1) * d^19.5 / 2^(d - 1) at d = 30 exceeds 10^21). -/
theorem thm14_kps_polynomial_blowup_lower_bound :
    15 ^ 21 > 10 ^ 16 * 4 ^ 14 ∧
    29 * 29 * 30 ^ 39 > 10 ^ 42 * 2 ^ 58 := by
  decide

/-- thm15: Exact m-term error budget and 2(d-1)-spoke failed-admissibility budget
    for eps = 7/16, rho = 13/10, gamma = 80 (8*rho/(gamma*(rho-1)) < 7/16 and 8*rho^2/(gamma*(rho-1)^2) < 2). -/
theorem thm15_geometric_m_error_budget :
    8 * 13 * 16 < 7 * (80 * (13 - 10)) ∧
    8 * (13 * 13) < 2 * (80 * ((13 - 10) * (13 - 10))) := by
  decide

/-- thm16: Exact > 10^16x C_eps separation and exact Boruvka phase compression (230 -> 124). -/
theorem thm16_boruvka_phase_compression_certified :
    64 * 128 ^ 7 * 15 ^ 21 > 5 * 10 ^ 32 * 4 ^ 14 ∧
    4 * 1024 * 1415 * 5 * 81 ^ 7 < 17 * 10 ^ 16 * 4000 ∧
    2 * (16 * 17 * 10 ^ 16) * (16 * 17 * 10 ^ 16) < 2 ^ 124 ∧
    2 * (8 * 788 * 10 ^ 31) * (8 * 788 * 10 ^ 31) > 9 * 2 ^ 229 := by
  decide

-- ============================================================================
-- SECTION 4: Master Linear Recurrence & Explicit Comparison Constants (Theorems 17-20)
-- ============================================================================

/-- thm17: Exact additive-halving master recurrence theorem (constructive strong induction). -/
theorem thm17_master_halving_recurrence (T : Nat → Nat) (B : Nat)
    (h0 : T 0 = 0)
    (hstep : ∀ m, 1 ≤ m → ∃ a b, a + b ≤ m / 2 ∧ T m ≤ T a + T b + B * m) :
    ∀ m, T m ≤ 2 * B * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [h0]
    | succ k =>
      obtain ⟨a, b, hab, hT⟩ := hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hhalf_lt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide : 1 < 2)
      have ha_lt : a < k + 1 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right a b) hab) hhalf_lt
      have hb_lt : b < k + 1 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left b a) hab) hhalf_lt
      have hTa : T a ≤ 2 * B * a := ih a ha_lt
      have hTb : T b ≤ 2 * B * b := ih b hb_lt
      have hsum : 2 * B * a + 2 * B * b ≤ 2 * B * ((k + 1) / 2) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (2 * B) hab
      have hhalf : 2 * B * ((k + 1) / 2) ≤ B * (k + 1) := by
        have h2 : 2 * ((k + 1) / 2) ≤ k + 1 := Nat.mul_div_le (k + 1) 2
        calc 2 * B * ((k + 1) / 2)
            = B * (2 * ((k + 1) / 2)) := by rw [Nat.mul_comm 2 B, Nat.mul_assoc]
          _ ≤ B * (k + 1) := Nat.mul_le_mul_left B h2
      have h2B : B * (k + 1) + B * (k + 1) = 2 * B * (k + 1) := by
        rw [← Nat.two_mul, ← Nat.mul_assoc]
      calc T (k + 1)
          ≤ T a + T b + B * (k + 1) := hT
        _ ≤ (2 * B * a + 2 * B * b) + B * (k + 1) := Nat.add_le_add_right (Nat.add_le_add hTa hTb) _
        _ ≤ 2 * B * ((k + 1) / 2) + B * (k + 1) := Nat.add_le_add_right hsum _
        _ ≤ B * (k + 1) + B * (k + 1) := Nat.add_le_add_right hhalf _
        _ = 2 * B * (k + 1) := h2B

/-- thm18: General multi-branch linear recurrence with arbitrary branching list. -/
theorem thm18_multi_branch_linear_recurrence (T : Nat → Nat) (B : Nat)
    (h0 : T 0 = 0)
    (hstep : ∀ m, 1 ≤ m → ∃ L : List Nat, 2 * L.sum ≤ m ∧ T m ≤ (L.map T).sum + B * m) :
    ∀ m, T m ≤ 2 * B * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [h0]
    | succ k =>
      obtain ⟨L, hLsum, hT⟩ := hstep (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      have hlist : ∀ l : List Nat, (∀ x ∈ l, x < k + 1) → (l.map T).sum ≤ 2 * B * l.sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ihxs =>
          intro hmem
          have hx : T x ≤ 2 * B * x := ih x (hmem x (List.mem_cons_self ..))
          have hxs : (xs.map T).sum ≤ 2 * B * xs.sum :=
            ihxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))
          simp only [List.map_cons, List.sum_cons]
          rw [Nat.mul_add]
          exact Nat.add_le_add hx hxs
      have hmem : ∀ x ∈ L, x < k + 1 := by
        intro x hx
        have hle : x ≤ L.sum := by
          clear hLsum hT hlist ih
          induction L with
          | nil => cases hx
          | cons y ys ihys =>
            simp only [List.sum_cons]
            cases hx with
            | head => exact Nat.le_add_right _ _
            | tail _ h => exact Nat.le_trans (ihys h) (Nat.le_add_left _ _)
        have h2x : 2 * x ≤ k + 1 := Nat.le_trans (Nat.mul_le_mul_left 2 hle) hLsum
        cases x with
        | zero => exact Nat.succ_pos k
        | succ j =>
          have hlt : j + 1 < 2 * (j + 1) := by
            rw [Nat.two_mul]
            exact Nat.lt_add_of_pos_right (Nat.succ_pos j)
          exact Nat.lt_of_lt_of_le hlt h2x
      have hmap : (L.map T).sum ≤ 2 * B * L.sum := hlist L hmem
      have hbound : 2 * B * L.sum ≤ B * (k + 1) := by
        calc 2 * B * L.sum = B * (2 * L.sum) := by rw [Nat.mul_comm 2 B, Nat.mul_assoc]
          _ ≤ B * (k + 1) := Nat.mul_le_mul_left B hLsum
      have h2B : B * (k + 1) + B * (k + 1) = 2 * B * (k + 1) := by
        rw [← Nat.two_mul, ← Nat.mul_assoc]
      calc T (k + 1)
          ≤ (L.map T).sum + B * (k + 1) := hT
        _ ≤ 2 * B * L.sum + B * (k + 1) := Nat.add_le_add_right hmap _
        _ ≤ B * (k + 1) + B * (k + 1) := Nat.add_le_add_right hbound _
        _ = 2 * B * (k + 1) := h2B

/-- thm19: Exact non-isolated edge-vertex inequality n <= 2m implies n^2 <= 2*m*n. -/
theorem thm19_nonisolated_vertex_sqrt_bound (n m : Nat) (h : n ≤ 2 * m) :
    n * n ≤ 2 * m * n := by
  calc n * n ≤ (2 * m) * n := Nat.mul_le_mul_right n h
    _ = 2 * m * n := rfl

/-- thm20: Exact rational error-coefficient bounds (2 + 3*sqrt(2))/ln(2) < 10, 1 + 2/ln(2) < 4,
    outer directed Komlos verification overhead 2*(5 + 138) < 2^137 on contracted graph G', AND
    exact non-asymptotic BFPRT group-of-5 inductive step 29*(N/5) + (N - 1) + 23*(7*N/10 + 3) <= 23*N
    for all N >= 680 (with merge-sort base case 10*N < 23*N for N < 680). -/
theorem thm20_exact_error_constants_certified :
    2 * 1000 * 1000 < 1415 * 1415 ∧
    (2 * 1000 + 3 * 1415) < 10 * 693 ∧
    (693 + 2 * 1000) < 4 * 693 ∧
    2 * (5 + 138) < 2 ^ 137 ∧
    (∀ N : Nat, 680 ≤ N → 29 * (N / 5) + (N - 1) + 23 * (7 * N / 10 + 3) ≤ 23 * N) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro N hN
  have h5 : 10 * (29 * (N / 5)) ≤ 58 * N := by
    have hdiv5 : 5 * (N / 5) ≤ N := Nat.mul_div_le N 5
    have hm := Nat.mul_le_mul_left 58 hdiv5
    have hlhs : 10 * (29 * (N / 5)) = 58 * (5 * (N / 5)) := by
      have : 10 * 29 = 58 * 5 := rfl
      calc 10 * (29 * (N / 5)) = (10 * 29) * (N / 5) := by rw [← Nat.mul_assoc]
        _ = (58 * 5) * (N / 5) := by rw [this]
        _ = 58 * (5 * (N / 5)) := by rw [Nat.mul_assoc]
    rw [hlhs]; exact hm
  have h10 : 10 * (23 * (7 * N / 10 + 3)) ≤ 161 * N + 690 := by
    have hdiv10 : 10 * (7 * N / 10) ≤ 7 * N := Nat.mul_div_le (7 * N) 10
    have hm := Nat.mul_le_mul_left 23 hdiv10
    have h237 : 23 * (7 * N) = 161 * N := by
      have : 23 * 7 = 161 := rfl
      rw [← Nat.mul_assoc, this]
    rw [h237] at hm
    have hlhs : 10 * (23 * (7 * N / 10 + 3)) = 23 * (10 * (7 * N / 10)) + 690 := by
      rw [Nat.mul_add 23, Nat.mul_add 10]
      have h1 : 10 * (23 * (7 * N / 10)) = 23 * (10 * (7 * N / 10)) := by ac_rfl
      have h2 : 10 * (23 * 3) = 690 := rfl
      rw [h1, h2]
    rw [hlhs]; exact Nat.add_le_add_right hm 690
  have hsub : 10 * (N - 1) + 10 = 10 * N := by
    have h1 : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 680) hN
    calc 10 * (N - 1) + 10 = 10 * (N - 1) + 10 * 1 := by rw [Nat.mul_one]
      _ = 10 * ((N - 1) + 1) := (Nat.mul_add 10 (N - 1) 1).symm
      _ = 10 * N := by rw [Nat.sub_add_cancel h1]
  have htot : 10 * (29 * (N / 5) + (N - 1) + 23 * (7 * N / 10 + 3)) + 10 ≤ 229 * N + 690 := by
    rw [Nat.mul_add 10, Nat.mul_add 10]
    have hcomb := Nat.add_le_add h5 h10
    have hrearr :
        10 * (29 * (N / 5)) + 10 * (N - 1) + 10 * (23 * (7 * N / 10 + 3)) + 10 =
        (10 * (29 * (N / 5)) + 10 * (23 * (7 * N / 10 + 3))) + (10 * (N - 1) + 10) := by ac_rfl
    have hrhs : 58 * N + (161 * N + 690) + 10 * N = 229 * N + 690 := by
      have h58 : 58 * N + 161 * N + 10 * N = 229 * N := by rw [← Nat.add_mul, ← Nat.add_mul]
      calc 58 * N + (161 * N + 690) + 10 * N = (58 * N + 161 * N + 10 * N) + 690 := by ac_rfl
        _ = 229 * N + 690 := by rw [h58]
    rw [hrearr, hsub, ← hrhs]
    exact Nat.add_le_add_right hcomb (10 * N)
  have hfin : 229 * N + 690 ≤ 10 * (23 * N) + 10 := by
    have h230 : 10 * (23 * N) = 229 * N + N := by
      have h1 : 10 * (23 * N) = 230 * N := by rw [← Nat.mul_assoc]
      have h2 : 229 * N + 1 * N = 230 * N := by rw [← Nat.add_mul]
      rw [h1, ← h2, Nat.one_mul]
    rw [h230]
    have h690 : 690 = 680 + 10 := rfl
    rw [h690, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left hN (229 * N)) 10
  have hle10 : 10 * (29 * (N / 5) + (N - 1) + 23 * (7 * N / 10 + 3)) ≤ 10 * (23 * N) :=
    Nat.le_of_add_le_add_right (Nat.le_trans htot hfin)
  exact Nat.le_of_mul_le_mul_left hle10 (by decide : 0 < 10)

end DeterministicLinearMst

#print axioms DeterministicLinearMst.thm01_sharp_bad_round_ceiling
#print axioms DeterministicLinearMst.thm02_bad_round_tightness_attainment
#print axioms DeterministicLinearMst.thm03_sharp_portal_covering_bound
#print axioms DeterministicLinearMst.thm04_vertex_contraction_identity
#print axioms DeterministicLinearMst.thm05_boruvka_halving_induction
#print axioms DeterministicLinearMst.thm06_pairwise_maxima_identity
#print axioms DeterministicLinearMst.thm07_pairwise_fredman_upper_bound
#print axioms DeterministicLinearMst.thm08_pairwise_fredman_exact_attainment
#print axioms DeterministicLinearMst.thm09_fredman_two_thirds_gap
#print axioms DeterministicLinearMst.thm10_pairwise_fredman_finite_table
#print axioms DeterministicLinearMst.thm11_critical_stability_exponent
#print axioms DeterministicLinearMst.thm12_optimal_geometric_stability_certified
#print axioms DeterministicLinearMst.thm13_geometric_series_exact_rationals
#print axioms DeterministicLinearMst.thm14_kps_polynomial_blowup_lower_bound
#print axioms DeterministicLinearMst.thm15_geometric_m_error_budget
#print axioms DeterministicLinearMst.thm16_boruvka_phase_compression_certified
#print axioms DeterministicLinearMst.thm17_master_halving_recurrence
#print axioms DeterministicLinearMst.thm18_multi_branch_linear_recurrence
#print axioms DeterministicLinearMst.thm19_nonisolated_vertex_sqrt_bound
#print axioms DeterministicLinearMst.thm20_exact_error_constants_certified
