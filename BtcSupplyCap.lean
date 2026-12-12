/-!
# Bitcoin's 21 million coin cap, checked by the Lean kernel

The block subsidy follows Bitcoin Core's `GetBlockSubsidy`
(`src/validation.cpp`, checked against `master` on 2026-12-11):

```cpp
CAmount GetBlockSubsidy(int nHeight, const Consensus::Params& consensusParams)
{
    int halvings = nHeight / consensusParams.nSubsidyHalvingInterval;
    // Force block reward to zero when right shift is undefined.
    if (halvings >= 64)
        return 0;
    CAmount nSubsidy = 50 * COIN;
    nSubsidy >>= halvings;
    return nSubsidy;
}
```

with `COIN = 100'000'000`, `MAX_MONEY = 21'000'000 * COIN`
(`src/consensus/amount.h`) and mainnet `nSubsidyHalvingInterval = 210000`
(`src/kernel/chainparams.cpp`).

Heights are natural numbers; `50 * COIN` is positive and below `2^63`, so the
signed 64-bit right shift in C++ agrees with `Nat.shiftRight` for every
`halvings < 64`.

No Mathlib, no `sorry`, no `native_decide`, no new axioms. Closed numeric facts
are checked with `decide`, which the kernel evaluates.
-/

namespace BtcSupplyCap

/-- Satoshis per bitcoin (`COIN`). -/
def COIN : Nat := 100000000

/-- `MAX_MONEY = 21'000'000 * COIN` satoshis. -/
def MAX_MONEY : Nat := 21000000 * COIN

/-- Bitcoin Core's `GetBlockSubsidy` on mainnet (halving interval 210000). -/
def subsidy (height : Nat) : Nat :=
  let halvings := height / 210000
  if halvings ≥ 64 then 0 else (50 * COIN) >>> halvings

/-- Total subsidy paid by the first `n` blocks (heights `0 … n-1`). -/
def totalSupply : Nat → Nat
  | 0 => 0
  | n + 1 => totalSupply n + subsidy n

/-! ## Eras: 210000-block stretches that pay the same subsidy -/

/-- Subsidy paid by every block of era `k`. -/
def eraReward (k : Nat) : Nat :=
  if k ≥ 64 then 0 else (50 * COIN) >>> k

/-- Total paid by the first `k` complete eras. -/
def eraTotal : Nat → Nat
  | 0 => 0
  | k + 1 => eraTotal k + 210000 * eraReward k

theorem subsidy_eq_eraReward (h : Nat) : subsidy h = eraReward (h / 210000) := rfl

theorem subsidy_in_era (k i : Nat) (hi : i < 210000) :
    subsidy (210000 * k + i) = eraReward k := by
  have h : (210000 * k + i) / 210000 = k := by omega
  show eraReward ((210000 * k + i) / 210000) = eraReward k
  rw [h]

/-- Inside era `k`, the running total grows by `eraReward k` per block. -/
theorem totalSupply_within_era (k : Nat) (hbase : totalSupply (210000 * k) = eraTotal k) :
    ∀ i, i ≤ 210000 → totalSupply (210000 * k + i) = eraTotal k + i * eraReward k := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.add_zero, Nat.zero_mul]
    exact hbase
  | succ i ih =>
    intro hi
    rw [← Nat.add_assoc]
    show totalSupply (210000 * k + i) + subsidy (210000 * k + i)
        = eraTotal k + (i + 1) * eraReward k
    rw [ih (by omega), subsidy_in_era k i (by omega), Nat.add_mul, Nat.one_mul,
      Nat.add_assoc]

/-- At the start of era `k` the running total is `eraTotal k`. -/
theorem totalSupply_era_start (k : Nat) : totalSupply (210000 * k) = eraTotal k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show totalSupply (210000 * (k + 1)) = eraTotal k + 210000 * eraReward k
    have h : 210000 * (k + 1) = 210000 * k + 210000 := by omega
    rw [h]
    exact totalSupply_within_era k ih 210000 (Nat.le_refl _)

/-- Any prefix of the chain, split into complete eras plus part of one era. -/
theorem totalSupply_eq_era (n : Nat) :
    totalSupply n = eraTotal (n / 210000) + n % 210000 * eraReward (n / 210000) := by
  have hn : n = 210000 * (n / 210000) + n % 210000 := by omega
  have hi : n % 210000 ≤ 210000 := by omega
  calc totalSupply n = totalSupply (210000 * (n / 210000) + n % 210000) := congrArg totalSupply hn
    _ = eraTotal (n / 210000) + n % 210000 * eraReward (n / 210000) :=
      totalSupply_within_era _ (totalSupply_era_start _) _ hi

/-! ## The subsidy runs out at era 33 -/

/-- From the 33rd halving on, `50 * COIN >>> k` is already 0
(`50 * COIN = 5·10^9 < 2^33`), well before the `halvings ≥ 64` guard. -/
theorem eraReward_eq_zero (k : Nat) (hk : 33 ≤ k) : eraReward k = 0 := by
  unfold eraReward
  split
  · rfl
  · rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le (by decide : 50 * COIN < 2 ^ 33) (Nat.pow_le_pow_right (by decide) hk)

theorem eraTotal_stable (j : Nat) : eraTotal (33 + j) = eraTotal 33 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    show eraTotal (33 + j) + 210000 * eraReward (33 + j) = eraTotal 33
    rw [eraReward_eq_zero _ (Nat.le_add_right 33 j), Nat.mul_zero, Nat.add_zero, ih]

theorem eraTotal_mono (k j : Nat) : eraTotal k ≤ eraTotal (k + j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [← Nat.add_assoc]
    show eraTotal k ≤ eraTotal (k + j) + 210000 * eraReward (k + j)
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The sum of the 33 paying eras, computed by the kernel. -/
theorem eraTotal_33 : eraTotal 33 = 2099999997690000 := by decide

/-! ## Main results -/

/-- No block at height 6,930,000 or later gets any subsidy. -/
theorem subsidy_zero_from (h : Nat) (hh : 6930000 ≤ h) : subsidy h = 0 := by
  show eraReward (h / 210000) = 0
  exact eraReward_eq_zero (h / 210000) (by omega)

/-- The last paying block is height 6,929,999, and it pays 1 satoshi. -/
theorem last_subsidy : subsidy 6929999 = 1 := by decide

/-- Once all subsidy is paid, the total is exactly 2,099,999,997,690,000 sats. -/
theorem totalSupply_eq_final (n : Nat) (hn : 6930000 ≤ n) :
    totalSupply n = 2099999997690000 := by
  rw [totalSupply_eq_era, eraReward_eq_zero (n / 210000) (by omega), Nat.mul_zero,
    Nat.add_zero]
  obtain ⟨j, hj⟩ : ∃ j, n / 210000 = 33 + j := ⟨n / 210000 - 33, by omega⟩
  rw [hj, eraTotal_stable, eraTotal_33]

/-- Every prefix of the chain has paid at most 2,099,999,997,690,000 sats. -/
theorem totalSupply_le (n : Nat) : totalSupply n ≤ 2099999997690000 := by
  rw [totalSupply_eq_era]
  have hi : n % 210000 ≤ 210000 := by omega
  have h1 : eraTotal (n / 210000) + n % 210000 * eraReward (n / 210000)
      ≤ eraTotal (n / 210000) + 210000 * eraReward (n / 210000) :=
    Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul hi (Nat.le_refl _))
  have h2 : eraTotal (n / 210000 + 1) ≤ eraTotal 33 := by
    have := eraTotal_mono (n / 210000 + 1) 33
    rw [Nat.add_comm (n / 210000 + 1) 33, eraTotal_stable] at this
    exact this
  rw [eraTotal_33] at h2
  exact Nat.le_trans h1 h2

/-- **The 21M cap.** Every prefix of the chain has paid strictly less than
`MAX_MONEY` = 21,000,000 BTC in block subsidy. -/
theorem totalSupply_lt_MAX_MONEY (n : Nat) : totalSupply n < MAX_MONEY :=
  Nat.lt_of_le_of_lt (totalSupply_le n) (by decide)

/-- The cap is missed by exactly 2,310,000 sats (0.0231 BTC), from rounding down
at each halving. -/
theorem shortfall : MAX_MONEY - 2099999997690000 = 2310000 := by decide

/-- Each single subsidy is at most 50 BTC, so it lies in Core's `MoneyRange`. -/
theorem subsidy_le_initial (h : Nat) : subsidy h ≤ 50 * COIN := by
  show eraReward (h / 210000) ≤ 50 * COIN
  unfold eraReward
  split
  · exact Nat.zero_le _
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _

theorem subsidy_moneyRange (h : Nat) : subsidy h ≤ MAX_MONEY :=
  Nat.le_trans (subsidy_le_initial h) (by decide)

/-! ## Sanity checks against known heights -/

theorem subsidy_genesis : subsidy 0 = 5000000000 := by decide
theorem subsidy_first_halving : subsidy 210000 = 2500000000 := by decide
theorem subsidy_2024_halving : subsidy 840000 = 312500000 := by decide

end BtcSupplyCap

#print axioms BtcSupplyCap.totalSupply_lt_MAX_MONEY
#print axioms BtcSupplyCap.totalSupply_eq_final
