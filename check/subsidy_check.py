COIN = 100_000_000
def subsidy(h): return 50 * COIN // 2 ** min(h // 210_000, 64)
total = sum(subsidy(h) for h in range(64 * 210_000))
assert total == 2_099_999_997_690_000
assert 21_000_000 * COIN - total == 2_310_000
assert subsidy(6_929_999) == 1 and subsidy(6_930_000) == 0
print("ok", total)
