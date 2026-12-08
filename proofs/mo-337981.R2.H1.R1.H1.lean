import OMAReductions.R_mo_337981_R2_H1_R1

/-!
# Prime-composite coprime pairs have distinct divisor-variance ratios

If a prime `p` and a coprime composite `c` satisfy
`(p : ℚ) * divisorVariance c = (c : ℚ) * divisorVariance p`,
then clearing denominators forces `p ∣ c.divisors.card`, whence `2 ^ (p - 1) ≤ c`.
Combining the universal bound `c.divisors.card ^ 2 ≤ 3 * c` with a two-term
lower bound on `divisorVariance c` gives `4 * p ^ 2 * (c - 1) ^ 4 ≤ 3 * c ^ 3 * (p - 1) ^ 4`,
which rules out every `(p, c)` except `(3, 4)`, handled directly.
-/

namespace OMA.P_mo_337981_R2_H1_R1_H1

open ArithmeticFunction OMA.S_mo_337981 OMA.R_mo_337981_R2
open scoped BigOperators

private lemma divisorVariance_prime {p : ℕ} (hp : p.Prime) :
    divisorVariance p = ((p : ℚ) - 1) ^ 2 / 4 := by
  rw [variance_formula p hp.pos, prime_moment 2 hp, prime_moment 1 hp]
  ring

private lemma divisorVariance_four : divisorVariance 4 = 14 / 9 := by
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  unfold divisorVariance
  rw [hdiv]
  norm_num

private lemma card_divisors_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ q ∈ n.primeFactors, (n.factorization q + 1) := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn

private lemma prod_erase_eq {s : Finset ℕ} {f : ℕ → ℕ} (a : ℕ) (h0 : a ∉ s → f a = 1) :
    ∏ q ∈ s, f q = f a * ∏ q ∈ s.erase a, f q := by
  by_cases ha : a ∈ s
  · exact (Finset.mul_prod_erase s f ha).symm
  · rw [h0 ha, one_mul, Finset.erase_eq_of_notMem ha]

private lemma pow_two_bound : ∀ a : ℕ, 4 * (a + 1) ^ 2 ≤ 9 * 2 ^ a
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | k + 3 => by
    have ih := pow_two_bound (k + 2)
    have hstep : 4 * (k + 3 + 1) ^ 2 ≤ 2 * (4 * (k + 2 + 1) ^ 2) := by
      have hid : 4 * (k + 3 + 1) ^ 2 + (4 * k ^ 2 + 16 * k + 8) = 2 * (4 * (k + 2 + 1) ^ 2) := by
        ring
      omega
    calc
      4 * (k + 3 + 1) ^ 2 ≤ 2 * (4 * (k + 2 + 1) ^ 2) := hstep
      _ ≤ 2 * (9 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
      _ = 9 * 2 ^ (k + 3) := by ring

private lemma pow_three_bound : ∀ b : ℕ, 3 * (b + 1) ^ 2 ≤ 4 * 3 ^ b
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := pow_three_bound (k + 1)
    have hstep : 3 * (k + 2 + 1) ^ 2 ≤ 3 * (3 * (k + 1 + 1) ^ 2) := by
      have hid : 3 * (k + 2 + 1) ^ 2 + (6 * k ^ 2 + 18 * k + 9) = 3 * (3 * (k + 1 + 1) ^ 2) := by
        ring
      omega
    calc
      3 * (k + 2 + 1) ^ 2 ≤ 3 * (3 * (k + 1 + 1) ^ 2) := hstep
      _ ≤ 3 * (4 * 3 ^ (k + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 4 * 3 ^ (k + 2) := by ring

private lemma pow_ge_five_bound {q : ℕ} (hq : 5 ≤ q) : ∀ e : ℕ, (e + 1) ^ 2 ≤ q ^ e
  | 0 => by norm_num
  | k + 1 => by
    have ih := pow_ge_five_bound hq k
    have hstep : (k + 1 + 1) ^ 2 ≤ (k + 1) ^ 2 * 5 := by
      have hid : (k + 1 + 1) ^ 2 + (4 * k ^ 2 + 6 * k + 1) = (k + 1) ^ 2 * 5 := by ring
      omega
    calc
      (k + 1 + 1) ^ 2 ≤ (k + 1) ^ 2 * 5 := hstep
      _ ≤ q ^ k * q := Nat.mul_le_mul ih hq
      _ = q ^ (k + 1) := by ring

private lemma card_divisors_sq_le_three_mul {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ^ 2 ≤ 3 * n := by
  set s := n.primeFactors
  set f := fun q => n.factorization q
  have hf0 : ∀ q, q ∉ s → f q = 0 := fun q hq =>
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have hτ : n.divisors.card ^ 2 =
      (f 2 + 1) ^ 2 * ((f 3 + 1) ^ 2 * ∏ q ∈ (s.erase 2).erase 3, (f q + 1) ^ 2) := by
    rw [card_divisors_eq_prod hn, ← Finset.prod_pow]
    rw [prod_erase_eq (s := s) (f := fun q => (f q + 1) ^ 2) 2 (fun h => by simp [hf0 2 h])]
    congr 1
    exact prod_erase_eq (s := s.erase 2) (f := fun q => (f q + 1) ^ 2) 3
      (fun h => by
        have h3 : 3 ∉ s := fun h3s => h (Finset.mem_erase.mpr ⟨by decide, h3s⟩)
        simp [hf0 3 h3])
  have hn_prod : n = 2 ^ f 2 * (3 ^ f 3 * ∏ q ∈ (s.erase 2).erase 3, q ^ f q) := by
    have hself : ∏ q ∈ s, q ^ f q = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    rw [← hself]
    rw [prod_erase_eq (s := s) (f := fun q => q ^ f q) 2 (fun h => by simp [hf0 2 h])]
    congr 1
    exact prod_erase_eq (s := s.erase 2) (f := fun q => q ^ f q) 3
      (fun h => by
        have h3 : 3 ∉ s := fun h3s => h (Finset.mem_erase.mpr ⟨by decide, h3s⟩)
        simp [hf0 3 h3])
  have hrest : ∏ q ∈ (s.erase 2).erase 3, (f q + 1) ^ 2 ≤
      ∏ q ∈ (s.erase 2).erase 3, q ^ f q := by
    apply Finset.prod_le_prod'
    intro q hq
    have hq3 : q ≠ 3 ∧ q ∈ s.erase 2 := Finset.mem_erase.mp hq
    have hq2 : q ≠ 2 ∧ q ∈ s := Finset.mem_erase.mp hq3.2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq2.2
    have hq5 : 5 ≤ q := by
      have h2 := hqp.two_le
      have h4 : q ≠ 4 := fun h => by rw [h] at hqp; exact absurd hqp (by decide)
      omega
    exact pow_ge_five_bound hq5 (f q)
  have h2 := pow_two_bound (f 2)
  have h3 := pow_three_bound (f 3)
  have h12 : 12 * n.divisors.card ^ 2 ≤ 36 * n := by
    rw [hτ, hn_prod]
    calc
      12 * ((f 2 + 1) ^ 2 * ((f 3 + 1) ^ 2 * ∏ q ∈ (s.erase 2).erase 3, (f q + 1) ^ 2))
          = (4 * (f 2 + 1) ^ 2) * ((3 * (f 3 + 1) ^ 2) *
              ∏ q ∈ (s.erase 2).erase 3, (f q + 1) ^ 2) := by ring
      _ ≤ (9 * 2 ^ f 2) * ((4 * 3 ^ f 3) * ∏ q ∈ (s.erase 2).erase 3, q ^ f q) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul h3 hrest)
      _ = 36 * (2 ^ f 2 * (3 ^ f 3 * ∏ q ∈ (s.erase 2).erase 3, q ^ f q)) := by ring
  omega

private lemma variance_two_term_lower {c : ℕ} (hc : 1 < c) :
    ((c : ℚ) - 1) ^ 2 / (2 * (c.divisors.card : ℚ)) ≤ divisorVariance c := by
  unfold divisorVariance
  set μ : ℚ := (∑ d ∈ c.divisors, (d : ℚ)) / (c.divisors.card : ℚ)
  have hsub : ({1, c} : Finset ℕ) ⊆ c.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self d (by omega)
  have hsum : ((1 : ℚ) - μ) ^ 2 + ((c : ℚ) - μ) ^ 2 ≤ ∑ d ∈ c.divisors, ((d : ℚ) - μ) ^ 2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => sq_nonneg ((d : ℚ) - μ))
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ c)] at h1
    simpa using h1
  have hpair : ((c : ℚ) - 1) ^ 2 / 2 ≤ ((1 : ℚ) - μ) ^ 2 + ((c : ℚ) - μ) ^ 2 := by
    nlinarith [sq_nonneg (2 * μ - (c : ℚ) - 1)]
  have hτ : (0 : ℚ) ≤ (c.divisors.card : ℚ) := Nat.cast_nonneg _
  rw [← div_div]
  exact div_le_div_of_nonneg_right (hpair.trans hsum) hτ

private lemma prime_dvd_card_divisors {p c : ℕ} (hp : p.Prime) (hc : 0 < c) (hcop : p.Coprime c)
    (heq : (p : ℚ) * divisorVariance c = (c : ℚ) * divisorVariance p) :
    p ∣ c.divisors.card := by
  set τ := sigma 0 c
  set s₁ := sigma 1 c
  set s₂ := sigma 2 c
  have hτ_eq : τ = c.divisors.card := by simp [τ, sigma_zero_apply]
  have hτ_pos : (0 : ℚ) < (τ : ℚ) := by exact_mod_cast sigma_pos 0 c (by omega)
  have hvf := variance_formula c hc
  have hnonneg : 0 ≤ (s₂ : ℚ) / (τ : ℚ) - ((s₁ : ℚ) / (τ : ℚ)) ^ 2 := by
    rw [← hvf]
    exact variance_nonneg c
  have hsub_q : (s₁ : ℚ) ^ 2 ≤ (τ : ℚ) * (s₂ : ℚ) := by
    have hmul := mul_nonneg (sq_nonneg (τ : ℚ)) hnonneg
    have hrew : (τ : ℚ) ^ 2 * ((s₂ : ℚ) / (τ : ℚ) - ((s₁ : ℚ) / (τ : ℚ)) ^ 2) =
        (τ : ℚ) * (s₂ : ℚ) - (s₁ : ℚ) ^ 2 := by
      field_simp [hτ_pos.ne']
    linarith
  have hsub : s₁ ^ 2 ≤ τ * s₂ := by exact_mod_cast hsub_q
  have hq : 4 * (p : ℚ) * ((τ : ℚ) * (s₂ : ℚ) - (s₁ : ℚ) ^ 2) =
      (c : ℚ) * (τ : ℚ) ^ 2 * ((p : ℚ) - 1) ^ 2 := by
    rw [hvf, divisorVariance_prime hp] at heq
    have hmul := congr_arg (fun x => x * (4 * (τ : ℚ) ^ 2)) heq
    field_simp [hτ_pos.ne'] at hmul
    linarith
  have hnat : 4 * p * (τ * s₂ - s₁ ^ 2) = c * τ ^ 2 * (p - 1) ^ 2 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hq' : ((4 * p * (τ * s₂ - s₁ ^ 2) : ℕ) : ℚ) =
        ((c * τ ^ 2 * (p - 1) ^ 2 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hsub, Nat.cast_sub hp1]
      exact hq
    exact_mod_cast hq'
  have hdvd : p ∣ c * τ ^ 2 * (p - 1) ^ 2 := ⟨4 * (τ * s₂ - s₁ ^ 2), by linarith⟩
  rcases hp.dvd_mul.mp hdvd with hleft | hright
  · have hτ2 : p ∣ τ ^ 2 := hcop.dvd_of_dvd_mul_left hleft
    rw [← hτ_eq]
    exact hp.dvd_of_dvd_pow hτ2
  · have hp1 : p ∣ p - 1 := hp.dvd_of_dvd_pow hright
    have hp2 := hp.two_le
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hp1
    omega

private lemma two_pow_pred_le_of_dvd_card {p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hdvd : p ∣ c.divisors.card) : 2 ^ (p - 1) ≤ c := by
  rw [card_divisors_eq_prod hc.ne'] at hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_le : p - 1 ≤ c.factorization q := by
    have hle : p ≤ c.factorization q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hq_dvd
    omega
  calc
    2 ^ (p - 1) ≤ q ^ (p - 1) := Nat.pow_le_pow_left hq.two_le _
    _ ≤ q ^ (c.factorization q) := Nat.pow_le_pow_right hq.pos hp_le
    _ ≤ c := Nat.le_of_dvd hc (Nat.ordProj_dvd c q)

private lemma sq_le_two_pow_of_ge_four : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | k + 5, _ => by
    have ih := sq_le_two_pow_of_ge_four (k + 4) (by omega)
    rw [pow_succ (2 : ℕ)]
    nlinarith

private lemma master_ineq {p c : ℕ} (hp : p.Prime) (hc : 1 < c)
    (heq : (p : ℚ) * divisorVariance c = (c : ℚ) * divisorVariance p) :
    4 * p ^ 2 * (c - 1) ^ 4 ≤ 3 * c ^ 3 * (p - 1) ^ 4 := by
  set τ := c.divisors.card
  have hτ_pos : (0 : ℚ) < (τ : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hlow := variance_two_term_lower hc
  have hp0 : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg _
  have hq : (p : ℚ) * (((c : ℚ) - 1) ^ 2 / (2 * (τ : ℚ))) ≤
      (c : ℚ) * (((p : ℚ) - 1) ^ 2 / 4) := by
    rw [← divisorVariance_prime hp, ← heq]
    exact mul_le_mul_of_nonneg_left hlow hp0
  have hq2 : 2 * (p : ℚ) * ((c : ℚ) - 1) ^ 2 ≤ (c : ℚ) * ((p : ℚ) - 1) ^ 2 * (τ : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hq (show (0 : ℚ) ≤ 4 * (τ : ℚ) by positivity)
    have hl : (p : ℚ) * (((c : ℚ) - 1) ^ 2 / (2 * (τ : ℚ))) * (4 * (τ : ℚ)) =
        2 * (p : ℚ) * ((c : ℚ) - 1) ^ 2 := by
      field_simp [hτ_pos.ne']
      ring
    have hr : (c : ℚ) * (((p : ℚ) - 1) ^ 2 / 4) * (4 * (τ : ℚ)) =
        (c : ℚ) * ((p : ℚ) - 1) ^ 2 * (τ : ℚ) := by ring
    linarith
  have hlin : 2 * p * (c - 1) ^ 2 ≤ c * (p - 1) ^ 2 * τ := by
    have hq2' : ((2 * p * (c - 1) ^ 2 : ℕ) : ℚ) ≤ ((c * (p - 1) ^ 2 * τ : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_sub hp.one_le]
      exact hq2
    exact_mod_cast hq2'
  have hsq : (2 * p * (c - 1) ^ 2) ^ 2 ≤ (c * (p - 1) ^ 2 * τ) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  have hτ2 : τ ^ 2 ≤ 3 * c := card_divisors_sq_le_three_mul (by omega)
  calc
    4 * p ^ 2 * (c - 1) ^ 4 = (2 * p * (c - 1) ^ 2) ^ 2 := by ring
    _ ≤ (c * (p - 1) ^ 2 * τ) ^ 2 := hsq
    _ = c ^ 2 * (p - 1) ^ 4 * τ ^ 2 := by ring
    _ ≤ c ^ 2 * (p - 1) ^ 4 * (3 * c) := Nat.mul_le_mul_left _ hτ2
    _ = 3 * c ^ 3 * (p - 1) ^ 4 := by ring

theorem main_proof : OMA.R_mo_337981_R2_H1_R1.H1 := by
  intro p c hp hc2 hnc hcop heq
  have hc4 : 4 ≤ c := by
    have hne2 : c ≠ 2 := fun h => hnc (h ▸ Nat.prime_two)
    have hne3 : c ≠ 3 := fun h => hnc (h ▸ Nat.prime_three)
    omega
  have hmaster := master_ineq hp (by omega) heq
  have hp_cases : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have hp2 := hp.two_le
    have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  rcases hp_cases with rfl | rfl | hp5
  · have h1 : 3 * c ≤ 4 * (c - 1) := by omega
    have h3 : (3 * c) ^ 3 ≤ (4 * (c - 1)) ^ 3 := Nat.pow_le_pow_left h1 3
    have h4 : 81 * c ^ 3 ≤ 64 * (c - 1) ^ 4 := by
      have hm := Nat.mul_le_mul h3 (show 3 ≤ c - 1 by omega)
      linarith [show (3 * c) ^ 3 * 3 = 81 * c ^ 3 by ring,
                show (4 * (c - 1)) ^ 3 * (c - 1) = 64 * (c - 1) ^ 4 by ring]
    have hc3_pos : 0 < c ^ 3 := by positivity
    omega
  · by_cases hc_eq : c = 4
    · subst hc_eq
      rw [divisorVariance_four, divisorVariance_prime Nat.prime_three] at heq
      norm_num at heq
    · have hc5 : 5 ≤ c := by omega
      have h1 : 4 * c ≤ 5 * (c - 1) := by omega
      have h3 : (4 * c) ^ 3 ≤ (5 * (c - 1)) ^ 3 := Nat.pow_le_pow_left h1 3
      have h4 : 256 * c ^ 3 ≤ 125 * (c - 1) ^ 4 := by
        have hm := Nat.mul_le_mul h3 (show 4 ≤ c - 1 by omega)
        linarith [show (4 * c) ^ 3 * 4 = 256 * c ^ 3 by ring,
                  show (5 * (c - 1)) ^ 3 * (c - 1) = 125 * (c - 1) ^ 4 by ring]
      have hc3_pos : 0 < c ^ 3 := by positivity
      omega
  · have hdvd := prime_dvd_card_divisors hp (by omega) hcop heq
    have hexp := two_pow_pred_le_of_dvd_card hp (by omega) hdvd
    have hc16 : 16 ≤ c := by
      have h16 : 2 ^ 4 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsq_p : (p - 1) ^ 2 ≤ c :=
      (sq_le_two_pow_of_ge_four (p - 1) (by omega)).trans hexp
    have hpow4_p : (p - 1) ^ 4 ≤ p ^ 2 * c := by
      have hle : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hm := Nat.mul_le_mul hle hsq_p
      linarith [show (p - 1) ^ 2 * (p - 1) ^ 2 = (p - 1) ^ 4 by ring]
    have hrhs : 3 * c ^ 3 * (p - 1) ^ 4 ≤ 3 * p ^ 2 * c ^ 4 := by
      have hm := Nat.mul_le_mul_left (3 * c ^ 3) hpow4_p
      linarith [show 3 * c ^ 3 * (p ^ 2 * c) = 3 * p ^ 2 * c ^ 4 by ring]
    have h15 : 15 * c ≤ 16 * (c - 1) := by omega
    have h15_4 : (15 * c) ^ 4 ≤ (16 * (c - 1)) ^ 4 := Nat.pow_le_pow_left h15 4
    have hc4_lt : 3 * c ^ 4 < 4 * (c - 1) ^ 4 := by
      have h4' : 50625 * c ^ 4 ≤ 65536 * (c - 1) ^ 4 := by
        linarith [show (15 * c) ^ 4 = 50625 * c ^ 4 by ring,
                  show (16 * (c - 1)) ^ 4 = 65536 * (c - 1) ^ 4 by ring]
      have hc4_pos : 0 < c ^ 4 := by positivity
      omega
    have hp2_pos : 0 < p ^ 2 := by positivity
    have hlt : 3 * p ^ 2 * c ^ 4 < 4 * p ^ 2 * (c - 1) ^ 4 := by
      have hm := Nat.mul_lt_mul_of_pos_left hc4_lt hp2_pos
      linarith [show p ^ 2 * (3 * c ^ 4) = 3 * p ^ 2 * c ^ 4 by ring,
                show p ^ 2 * (4 * (c - 1) ^ 4) = 4 * p ^ 2 * (c - 1) ^ 4 by ring]
    omega

end OMA.P_mo_337981_R2_H1_R1_H1

theorem OMA.solution : OMA.R_mo_337981_R2_H1_R1.H1 :=
  OMA.P_mo_337981_R2_H1_R1_H1.main_proof
