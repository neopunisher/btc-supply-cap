![bitcoin-lean-formalization](.github/banner.png)

# bitcoin-lean-formalization
Lean 4 proof (no Mathlib) that Bitcoin's block subsidy, modeled on Bitcoin Core's GetBlockSubsidy, never reaches 21,000,000 BTC.
- totalSupply_lt_MAX_MONEY: every prefix of the chain stays under MAX_MONEY.
- totalSupply_eq_final: from height 6,930,000 the total is exactly 2,099,999,997,690,000 sats (2,310,000 short of 21M).
- subsidy_zero_from: no subsidy from height 6,930,000.
Builds with `lake build` on Lean 4.36.0; axioms only propext and Quot.sound; no sorry or native_decide. Covers the subsidy only, not fees, other consensus rules or historical bugs. check/subsidy_check.py re-checks the numbers block by block.
