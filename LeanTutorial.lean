-- AnkYog
-- Let's Program Proofs in Lean - Math on a Computer!

import Mathlib
-- Remember to import Mathlib if you want to use it.

set_option pp.proofs true

/-
  To type these symbols:
  · `∀` <= \for
  · `∃` <= \exist
  · `→` <= \imp
  · `∧` <= \and
  · `∨` <= \or
  · `¬` <= \not
  · `∣` <= \| ("divides")
  · `⟨` <= \<
  · `√` <= \sqrt
  · `≤` <= \le
  · `≥` <= \ge
  · `·` <= \.
-/

/-
  Every theorem in the video is written down below.
  The first half contains `sorry` for each proof,
  so you can fill it in as you go along.
  The second half contains the same theorems
  but with the complete proof, for reference.
-/



-- FIRST HALF
-- THEOREMS WITH `sorry`

theorem th (h : 2 = 2)
  : 2 = 2 :=
    sorry

def iden (n : Int)
  : Int :=
    n

#check iden

#check th

-- Use the `exact` tactic here
theorem th1 (h : 2 = 2)
  : 2 = 2 := by
    sorry

-- Use the `norm_num` tactic here
theorem th2
  : 2 = 2 := by
    sorry



-- Mathlib

#check Nat.add_comm
#check Nat.add_comm 1 2

theorem plus_comm
  : ∀ (a b : Nat), a + b = b + a := by
    sorry

theorem alg1
  : ∀ (a b c : Nat),
    a * (b + c) = a * (c + b) := by
      sorry

theorem alg2
  : ∀ (a b c d : Nat),
      (c + d)^2 + c * (a + b)^2 =
        c^2 + d^2 + 2*c*d
          + c * a^2 + c * (b^2 + 2*a*b) := by
    sorry



-- More Proofs

-- 10 is even
theorem ev10
  : Even 10 := by
    sorry

-- If a number is even, then 2 divides it.
theorem two_div_even
  : ∀ (n : Nat), Even n → 2 ∣ n := by
    sorry

#check ev10

#check two_div_even 10

#check two_div_even 10 ev10

-- 2 divides 10
theorem two_div_10
  : 2 ∣ 10 := by
    sorry



-- Create your own definition

-- Define a prime number
def PrimeNum (n : Nat) : Prop :=
  n ≥ 2 ∧ (∀ m : Nat, m ∣ n → (m = 1 ∨ m = n))

-- 1 is not prime
theorem not_prime_1 : ¬ PrimeNum 1 := by
  sorry

-- 9 is not prime
theorem not_prime_9 : ¬ PrimeNum 9 := by
  sorry

#check Nat.eq_zero_of_dvd_of_lt

-- 5 is prime
theorem prime_5 : PrimeNum 5 := by
  sorry



-- First Proof
/-
   There exists an irrational number `x`
   and an irrational number `y`
   such that `x^y` is rational.
-/

#check Classical.em

#check irrational_sqrt_two

#check Real.rpow_mul

theorem exists_irrat_pow_irrat_rat
  : ∃ (x y : ℝ),
    Irrational x ∧ Irrational y ∧
      ¬ (Irrational (x ^ y)) := by
    sorry



-- Second Proof
-- There exist infinite primes.

#check Nat.exists_prime_and_dvd

#check Nat.factorial_pos

#check Classical.byContradiction

#check Nat.dvd_factorial

#check Nat.dvd_add_right

#check Nat.Prime.two_le

#check Nat.eq_zero_of_dvd_of_lt

theorem primes_infinite
  : ∀ n, ∃ p, Nat.Prime p ∧ p > n := by
    sorry



-- Third Proof
-- Every onto (surjective) function has a right inverse.

open Classical

#check choose

#check choose_spec

theorem surj_imp_right_inv
  {A B : Type}
  : ∀ f : A → B,
      Function.Surjective f →
        ∃ g : B → A,
          ∀ y : B, f (g y) = y := by
    sorry







-- SECOND HALF
-- COMPLETE PROOFS

theorem th' (h : 2 = 2)
  : 2 = 2 :=
    h

def iden' (n : Int)
  : Int :=
    n

#check iden'

#check th'

theorem th1' (h : 2 = 2)
  : 2 = 2 := by
    exact h

theorem th2'
  : 2 = 2 := by
    norm_num



-- Mathlib

#check Nat.add_comm
#check Nat.add_comm 1 2

theorem plus_comm'
  : ∀ (a b : Nat), a + b = b + a := by
    intro a b
    have h := Nat.add_comm a b
    exact h

theorem alg1'
  : ∀ (a b c : Nat),
    a * (b + c) = a * (c + b) := by
      intro a b c
      have h : b + c = c + b := by
        have g := Nat.add_comm b c
        exact g
      rw [h]

theorem alg2'
  : ∀ (a b c d : Nat),
      (c + d)^2 + c * (a + b)^2 =
        c^2 + d^2 + 2*c*d
          + c * a^2 + c * (b^2 + 2*a*b) := by
    intro a b c d
    ring



-- More Proofs

-- 10 is even
theorem ev10'
  : Even 10 := by
    unfold Even
    use 5

-- If a number is even, then 2 divides it.
theorem two_div_even'
  : ∀ (n : Nat), Even n → 2 ∣ n := by
    intro n
    intro n_even
    unfold Even at n_even
    obtain ⟨r, hr⟩ := n_even
    have n_eq_2r : n = 2 * r := by
      rw [hr]
      ring
    rw [n_eq_2r]
    simp

#check ev10'

#check two_div_even' 10

#check two_div_even' 10 ev10

-- 2 divides 10
theorem two_div_10'
  : 2 ∣ 10 := by
    have h := two_div_even' 10 ev10
    exact h



-- Create your own definition

def PrimeNum' (n : Nat) : Prop :=
  n ≥ 2 ∧ (∀ m : Nat, m ∣ n → (m = 1 ∨ m = n))

-- 1 is not prime
theorem not_prime_1' : ¬ PrimeNum' 1 := by
  intro pr1
  unfold PrimeNum' at pr1
  obtain ⟨hl, hr⟩ := pr1
  contradiction

-- 9 is not prime
theorem not_prime_9' : ¬ PrimeNum' 9 := by
  intro pr9
  unfold PrimeNum' at pr9
  obtain ⟨hl, hr⟩ := pr9
  have hr_3 := hr 3
  have div : 3 ∣ 9 := by norm_num
  have or_cases := hr_3 div
  rcases or_cases with c1 | c2
  · contradiction
  · contradiction

#check Nat.eq_zero_of_dvd_of_lt

-- 5 is prime
theorem prime_5' : PrimeNum' 5 := by
  unfold PrimeNum'
  have g1 : 5 ≥ 2 := by
    norm_num
  have g2 : ∀ (m : Nat), m ∣ 5 → m = 1 ∨ m = 5 := by
    intro m h_m_div_5
    match m with
    | 0 => contradiction
    | 1 =>
      have h : 1 = 1 := by norm_num
      exact Or.inl h
    | 2 => contradiction
    | 3 => contradiction
    | 4 => contradiction
    | 5 =>
      have h : 5 = 5 := by norm_num
      exact Or.inr h
    | n + 6 =>
      have h1 : 5 < n + 6 := by norm_num
      have h2 := Nat.eq_zero_of_dvd_of_lt h_m_div_5 h1
      contradiction
  exact ⟨g1, g2⟩



-- First Proof
/-
   There exists an irrational number `x`
   and an irrational number `y`
   such that `x^y` is rational.
-/

#check Classical.em

#check irrational_sqrt_two

#check Real.rpow_mul

theorem exists_irrat_pow_irrat_rat'
  : ∃ (x y : ℝ),
    Irrational x ∧ Irrational y ∧
      ¬ (Irrational (x ^ y)) := by
    have em := Classical.em (Irrational (√2 ^ √2))
    rcases em with hl | hr
    · use √2 ^ √2, √2
      have eq : (√2^√2)^√2 = 2 := by
        calc
          (√2^√2)^√2 = √2^(√2 * √2) := by
            have nonneg_sqrt2 : 0 ≤ √2 := by simp
            have h := Real.rpow_mul nonneg_sqrt2 √2 √2
            rw [h]
          _ = √2^(2) := by simp
          _ = 2 := by simp
      have rat : ¬ Irrational ((√2^√2)^√2) := by
        rw [eq]
        simp
      have irrat : Irrational √2 := by
        exact irrational_sqrt_two
      exact ⟨hl, irrat, rat⟩
    · use √2, √2
      have irrat : Irrational √2 := by
        exact irrational_sqrt_two
      exact ⟨irrat, irrat, hr⟩



-- Second Proof
-- There exist infinite primes.

#check Nat.exists_prime_and_dvd

#check Nat.factorial_pos

#check Classical.byContradiction

#check Nat.dvd_factorial

#check Nat.dvd_add_right

#check Nat.Prime.two_le

#check Nat.eq_zero_of_dvd_of_lt

theorem primes_infinite'
  : ∀ n, ∃ p, Nat.Prime p ∧ p > n := by
    intro n
    have not1 : n.factorial + 1 ≠ 1 := by
      have h := Nat.factorial_pos n
      linarith
    have p_exists := Nat.exists_prime_and_dvd not1
    obtain ⟨p, p_prime, p_dvd_nfp1⟩ := p_exists
    use p
    have plen_false : ¬ (p > n) → False := by
      intro plen
      push_neg at plen
      have pgt1 : 1 < p := by
        have h := Nat.Prime.two_le p_prime
        linarith
      have pgt0 : 0 < p := by
        linarith
      have p_dvd_nf : p ∣ n.factorial := by
        have h := Nat.dvd_factorial pgt0 plen
        exact h
      have p_dvd_1 : p ∣ 1 := by
        obtain ⟨hl,hr⟩ := Nat.dvd_add_right p_dvd_nf
        have h := hl p_dvd_nfp1
        exact h
      have f : 1 = 0 := by
        have h := Nat.eq_zero_of_dvd_of_lt p_dvd_1 pgt1
        exact h
      contradiction
    have pgtn : p > n := by
      have h := Classical.byContradiction plen_false
      exact h
    exact ⟨p_prime, pgtn⟩



-- Third Proof
-- Every onto (surjective) function has a right inverse.

open Classical in

#check choose

#check choose_spec

theorem surj_imp_right_inv'
  {A B : Type}
  : ∀ f : A → B,
      Function.Surjective f →
        ∃ g : B → A,
          ∀ y : B, f (g y) = y := by
    intro f surjf
    unfold Function.Surjective at surjf
    -- `surjf y : ∃ a : A, f a = y`
    let g :=
      fun y =>
        choose (surjf y)
        -- choose an `a` from `∃ a : A, f a = y`
    use g
    intro b
    -- `g b` must be `choose (surjf b)`
    unfold g
    -- `choose (surjf b)` chosen from `∃ a : A, f a = b`
    -- So, `f (choose (surjf b)) = b` must be true
    have h := choose_spec (surjf b)
    exact h
