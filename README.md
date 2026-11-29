# Congruent numbers

Lean 4 formalisations of classical theorems that certain integers are **not congruent numbers**.

## 10 is not a congruent number

Formalisation of the theorem that **10 is not a congruent number**: there is no right triangle with rational sides and area 10. Equivalently, the elliptic curve \(y^2 = x^3 - 100x\) has Mordell–Weil rank 0 over \(\mathbb{Q}\), with rational points \(\{O,\ (0,0),\ (10,0),\ (-10,0)\}\). The same holds for every \(10k^2\) (\(k \neq 0\)).

The argument is a 2-descent in Fermat's style. If \(a^2 \pm 10c^2\) are both squares and \(c \neq 0\), one obtains a primitive Pythagorean triple with \(PQ = 5c^2\). Writing \(P = r^2-s^2\) and \(Q = 2rs\), the pairwise coprime factors \(r\), \(s\), \(r-s\) and \(r+s\) have product \(10\cdot\square\). Of the eight ways to place the factors 2 and 5, six are impossible modulo 5 (since \(\pm 2\) are non-residues), one is impossible modulo 8, and the last case produces a strictly smaller solution.

This repository is pinned to Lean v4.33.1, Mathlib v4.33.1, and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) commit [`f606af16`](https://github.com/google-deepmind/formal-conjectures/commit/f606af160664c5a10952e9a957b100a1cd45bbeb), so the theorems are checked against that repository's definition of `CongruentNumber.congruentNumber`.

```bash
lake exe cache get
lake build
```

The main results in [`CongruentNumberTen.lean`](CongruentNumberTen.lean) are:

- `CongruentNumberTen.ten_descent` — no integers with \(c \neq 0\) make both \(a^2+10c^2\) and \(a^2-10c^2\) squares
- `CongruentNumberTen.points_cong_ten` / `rank_cong_ten` — full rational point list and rank 0 for \(y^2 = x^3-100x\)
- `CongruentNumberTen.not_congruentNumber_10` — 10 is not a congruent number
- `CongruentNumberTen.not_congruentNumber_10_mul_sq` — \(10k^2\) is not a congruent number for \(k \neq 0\)

## Genocchi (1855): primes `p ≡ 3 (mod 8)`

[`CongruentNumberGenocchi.lean`](CongruentNumberGenocchi.lean) formalises Genocchi's theorem: if `p` is a prime with `p ≡ 3 (mod 8)`, then `p` (and every `p k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - p² k⁴ x` has Mordell–Weil rank 0 over `ℚ`. The argument is again a 2-descent, using that `-1` and `2` are quadratic non-residues modulo such a prime.

The main results are:

- `CongruentNumberGenocchi.genocchi_descent` — no integers with `c ≠ 0` make both `a² + p c²` and `a² - p c²` squares
- `CongruentNumberGenocchi.rank_cong_genocchi` — rank 0 for `n = p k²`
- `CongruentNumberGenocchi.not_congruentNumber_genocchi` — `p k²` is not a congruent number
- `CongruentNumberGenocchi.not_congruentNumber_prime` — in particular `p` itself is not a congruent number

## `2p` for primes `p ≡ 5 (mod 8)`

[`CongruentNumberTwoP.lean`](CongruentNumberTwoP.lean) formalises the theorem that if `p` is a prime with `p ≡ 5 (mod 8)`, then `2p` (and every `2p k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - (2p k²)² x` has Mordell–Weil rank 0 over `ℚ`. This generalises the `n = 10` case (`p = 5`). The argument is a 2-descent: `±2` are non-residues modulo such a prime, and `2p ≡ 10 (mod 16)`.

The main results are:

- `CongruentNumberTwoP.two_p_descent` — no integers with `c ≠ 0` make both `a² + 2p c²` and `a² - 2p c²` squares
- `CongruentNumberTwoP.rank_cong_two_p` / `rank_cong_two_p_sq` — rank 0 for `n = 2p` and `n = 2p k²`
- `CongruentNumberTwoP.not_congruentNumber_two_p` — `2p` is not a congruent number
- `CongruentNumberTwoP.not_congruentNumber_two_p_sq` — `2p k²` is not a congruent number for `k ≠ 0`

## `pq` for distinct primes `p ≡ q ≡ 3 (mod 8)`

[`CongruentNumberPQ.lean`](CongruentNumberPQ.lean) formalises Genocchi's two-prime case: if `p` and `q` are distinct primes with `p ≡ q ≡ 3 (mod 8)`, then `pq` (and every `pq k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - (pq k²)² x` has Mordell–Weil rank 0 over `ℚ`. The argument is a 2-descent: `-1` and `2` are non-residues modulo such primes, `pq ≡ 1` or `9` (mod 16), and quadratic reciprocity rules out the mixed factorizations.

The main results are:

- `CongruentNumberPQ.pq_descent` — no integers with `c ≠ 0` make both `a² + pq c²` and `a² - pq c²` squares
- `CongruentNumberPQ.rank_cong_pq` / `rank_cong_pq_sq` — rank 0 for `n = pq` and `n = pq k²`
- `CongruentNumberPQ.not_congruentNumber_pq` — `pq` is not a congruent number
- `CongruentNumberPQ.not_congruentNumber_pq_sq` — `pq k²` is not a congruent number for `k ≠ 0`


## 17 is not a congruent number

[`CongruentNumberSeventeen.lean`](CongruentNumberSeventeen.lean) formalises the theorem that **17 is not a congruent number**: there is no right triangle with rational sides and area 17. Equivalently, the elliptic curve \(y^2 = x^3 - 289x\) has Mordell–Weil rank 0 over \(\mathbb{Q}\), with rational points \(\{O,\ (0,0),\ (17,0),\ (-17,0)\}\). The same holds for every \(17k^2\) (\(k \neq 0\)).

The argument is a 2-descent in Fermat's style. After the first descent, three residual branches remain. Each reduces to a biquadratic equation \(m^4 + t m^2 n^2 + c^2 n^4 = 17 g^2\) with \(m, n\) coprime; quadratic reciprocity shows that \(m\) and \(n\) are squares modulo 17, which a finite check modulo 17 rules out.

The main results are:

- `CongruentNumberSeventeen.descent17` — no integers with \(c \neq 0\) make both \(a^2+17c^2\) and \(a^2-17c^2\) squares
- `CongruentNumberSeventeen.rank_cong17` / `rank_cong17_sq` — rank 0 for \(n = 17\) and \(n = 17k^2\)
- `CongruentNumberSeventeen.not_congruentNumber_17` — 17 is not a congruent number
- `CongruentNumberSeventeen.not_congruentNumber_17_mul_sq` — \(17k^2\) is not a congruent number for \(k \neq 0\)


## `2pq` for distinct primes `p ≡ q ≡ 5 (mod 8)`

[`CongruentNumberTwoPQ.lean`](CongruentNumberTwoPQ.lean) formalises the theorem that if `p` and `q` are distinct primes with `p ≡ q ≡ 5 (mod 8)`, then `2pq` (and every `2pq k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - (2pq k²)² x` has Mordell–Weil rank 0 over `ℚ`. The argument is a 2-descent: when `r` is even every placement dies modulo `4`; when `s` is even, all placements of `p` and `q` but one die by a Legendre-symbol computation (using `(2/ℓ) = -1`, `(-1/ℓ) = 1` and quadratic reciprocity), and the remaining case (`r = α²`, `s = 2pq β²`) produces a strictly smaller solution.

The main results are:

- `CongruentNumberTwoPQ.two_pq_descent` — no integers with `c ≠ 0` make both `a² + 2pq c²` and `a² - 2pq c²` squares
- `CongruentNumberTwoPQ.rank_cong_two_pq` / `rank_cong_two_pq_sq` — rank 0 for `n = 2pq` and `n = 2pq k²`
- `CongruentNumberTwoPQ.not_congruentNumber_two_pq` — `2pq` is not a congruent number
- `CongruentNumberTwoPQ.not_congruentNumber_two_pq_sq` — `2pq k²` is not a congruent number for `k ≠ 0`


## `2pq` for distinct primes `p ≡ q ≡ 3 (mod 8)`

[`CongruentNumberTwoPQThree.lean`](CongruentNumberTwoPQThree.lean) formalises the theorem that if `p` and `q` are distinct primes with `p ≡ q ≡ 3 (mod 8)`, then `2pq` (and every `2pq k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - (2pq k²)² x` has Mordell–Weil rank 0 over `ℚ`. The argument is a 2-descent: for such primes both `-1` and `2` are non-residues and `(q/p) = -(p/q)`. When `r` is even, most placements die modulo `8` and the rest by a Legendre-symbol computation; when `s` is even, all placements of `p` and `q` but one die by a Legendre-symbol computation, and the remaining case (`r = α²`, `s = 2pq β²`) produces a strictly smaller solution.

The main results are:

- `CongruentNumberTwoPQThree.two_pq_descent` — no integers with `c ≠ 0` make both `a² + 2pq c²` and `a² - 2pq c²` squares
- `CongruentNumberTwoPQThree.rank_cong_two_pq` / `rank_cong_two_pq_sq` — rank 0 for `n = 2pq` and `n = 2pq k²`
- `CongruentNumberTwoPQThree.not_congruentNumber_two_pq` — `2pq` is not a congruent number
- `CongruentNumberTwoPQThree.not_congruentNumber_two_pq_sq` — `2pq k²` is not a congruent number for `k ≠ 0`


## `2pq` for primes `p ≡ 3 (mod 8)`, `q ≡ 7 (mod 8)` with `(p/q) = -1`

[`CongruentNumberTwoPQThreeSeven.lean`](CongruentNumberTwoPQThreeSeven.lean) formalises the theorem that if `p` and `q` are primes with `p ≡ 3 (mod 8)`, `q ≡ 7 (mod 8)` and `(p/q) = -1`, then `2pq` (and every `2pq k²` for `k ≠ 0`) is not a congruent number. Equivalently, `y² = x³ - (2pq k²)² x` has Mordell–Weil rank 0 over `ℚ`. The complementary condition `(p/q) = 1` is not always non-congruent (e.g. `2·3·23 = 138`). The argument is a 2-descent: here `(2/p) = (-1/p) = (-1/q) = -1`, `(2/q) = 1`, and quadratic reciprocity gives `(q/p) = 1`. Every placement of `p` and `q` dies either modulo `8` or by a Legendre-symbol computation, except `r = α²`, `s = 2pq β²`, which produces a strictly smaller solution.

The main results are:

- `CongruentNumberTwoPQThreeSeven.two_pq_three_seven_descent` — no integers with `c ≠ 0` make both `a² + 2pq c²` and `a² - 2pq c²` squares
- `CongruentNumberTwoPQThreeSeven.rank_cong_two_pq_three_seven` / `rank_cong_two_pq_three_seven_sq` — rank 0 for `n = 2pq` and `n = 2pq k²`
- `CongruentNumberTwoPQThreeSeven.not_congruentNumber_two_pq_three_seven` — `2pq` is not a congruent number
- `CongruentNumberTwoPQThreeSeven.not_congruentNumber_two_pq_three_seven_sq` — `2pq k²` is not a congruent number for `k ≠ 0`

The proofs use no `sorry` and no `native_decide`. They depend only on the standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`.

Credit: Euler's Mules team, Jonathan Stokes.
