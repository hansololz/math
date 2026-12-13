# Nicomachus' theorem (smoke test)

1³ + 2³ + … + n³ = (1 + 2 + … + n)².

Known proof: Gauss gives 2·(1+…+n) = n(n+1); then show 4·∑ i³ = n²(n+1)² by induction
(Finset.sum_range_succ, ring). Useful stepping stones: the Gauss formula in multiplied-out form
(avoid division in ℕ), the cube-sum closed form times 4, and small cases n = 0..5.
