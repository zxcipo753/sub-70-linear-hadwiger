#!/usr/bin/env python3
"""Numerical certificates for cumulative thinning and linear colouring bounds.

Run with Python 3.8 or later. Integers and fractions decide every test.
The article proves the graph constructions and the stopped-game arguments.
"""

import json
from enum import IntEnum
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

RESULTS = {}
MODE = {"C": "ordinary", "L": "list", "P": "paint"}
GRID = 10**35
CHECKS = 0


def check(value, label):
    global CHECKS
    if not value:
        raise AssertionError(label)
    CHECKS += 1


@lru_cache(None)
def exp_bounds(x):
    """Bracket exp(x) by reducing to [0,1/2], summing, and squaring outwards."""
    x = F(x)
    if x < 0:
        lower, upper = exp_bounds(-x)
        return 1 / upper, 1 / lower
    halvings = 0
    while x > F(1, 2):
        x /= 2
        halvings += 1
    term = partial_sum = F(1)
    for i in range(1, 37):
        term *= x / i
        partial_sum += term

    def down(z):
        return F(int(z * GRID), GRID)

    def up(z):
        return F(ceil(z * GRID), GRID)

    lower, upper = down(partial_sum), up(partial_sum + term * x / 37 / (1 - x / 38))
    for _ in range(halvings):
        lower, upper = down(lower * lower), up(upper * upper)
    return lower, upper


def exp_lower(x):
    return exp_bounds(x)[0]


def exp_upper(x):
    return exp_bounds(x)[1]


def sqrt_up(x):
    """Upper endpoint on the rational grid, including perfect squares."""
    v = F(x)
    return F(1 + isqrt(v.numerator * GRID**2 // v.denominator), GRID)


def eventually(rate, u, coeff, power):
    """Certify exp(rate*v) > coeff*v**power for every real v >= u."""
    check(
        rate * u >= power and exp_lower(rate * u) > coeff * F(u) ** power,
        "monotone exponential envelope",
    )


def log_upper(x):
    # Enclose a positive logarithm to a thousandth using certified exponentials.
    x = F(x)
    lo, hi = 0, 1000
    while exp_lower(F(hi, 1000)) < x:
        hi *= 2
    while hi - lo > 1:
        m = (hi + lo) // 2
        if exp_lower(F(m, 1000)) >= x:
            hi = m
        else:
            lo = m
    return F(hi, 1000)


U0 = 735
JUNCTION, DISTRICT = F(20600, 1993), F(25960, 1993)


def finite_edges(max_order, max_clique):
    """Iterate the contraction recurrence in increasing rank and order.

    avg[r] stores the maximum average-degree floor through order r, including
    zero. Each update is an upper bound, even before the integer loop settles.
    """
    U = {2: [0] * (max_order + 1)}
    for j in range(3, max_clique + 1):
        avg = [0]
        for r in range(1, max_order + 1):
            avg.append(max(avg[-1], 2 * U[j - 1][r] // r))
        col = [0]
        for n in range(1, max_order + 1):
            if n < j:
                col.append(comb(n, 2))
                continue
            cap = min(comb(n, 2) - 1, col[-1] + n - 1)
            while True:
                new = min(cap, col[-1] + 1 + avg[(2 * cap) // n])
                if new == cap:
                    break
                cap = new
            col.append(cap)
        U[j] = col
    return U


def small_density_bounds():
    """Check all neighbourhood sizes, then the seven smaller block windows."""
    edge_bounds = finite_edges(2000, 99)
    extrema = RESULTS["finite_edge_recurrence"] = {
        "max_order": 2000,
        "max_rank": 99,
        "ranges": {},
    }
    windows = RESULTS["smaller_density_windows"] = []
    for scale, limit in [(5, 34), (10, 100)]:
        rows = []
        for h in range(3, limit + 1):
            d = scale * (h - 1) - 1
            gaps = [(d * n - 2 * edge_bounds[h - 1][n], n) for n in range(d + 1, 2 * d + 1)]
            gap, order = min(gaps)
            check(gap > 0, "positive edge gap at every neighbourhood order")
            rows.append(
                {
                    "excluded_order": h,
                    "density": d,
                    "orders_checked": d,
                    "minimum_twice_edge_gap": gap,
                    "attaining_order": order,
                }
            )
        extrema["ranges"][str(scale)] = rows

    # h in [100,65536], k=5h-6>=4.94h. Reed-Wood 2.5 yields minimum degree >= p n.
    rows = [
        ("4.94", "6.30", 4, ".0863"),
        ("6.30", "7.10", 5, ".0556"),
        ("7.10", "7.42", 5, ".0829"),
        ("7.42", "7.52", 6, ".0243"),
        ("7.52", "7.56", 6, ".0256"),
        ("7.56", "11.36", 6, ".0278"),
        ("11.36", "20", 6, ".0301"),
    ]
    check(
        F(rows[0][0]) == F("4.94") and F(rows[-1][1]) == 20,
        "complete coverage of the smaller density interval",
    )
    check(
        all(F(left[1]) == F(right[0]) for left, right in zip(rows, rows[1:])),
        "adjacent windows have a common endpoint",
    )
    for lower, upper, b, reserve in rows:
        low, high, eta = F(lower), F(upper), F(reserve)
        p = max(F("0.6518"), F("4.94") / high)
        q = 1 - p
        check(b <= low, "block size fits the lower end of the window")
        # Blocks with two components of orders >=2 have >=2(b-2) separated pairs.
        # A singleton already gives b-1 separated pairs; charge its remaining fraction.
        singleton_weight = 1 - F(b - 1, 2 * (b - 2))
        dis = F(comb(b, 2), 2 * (b - 2)) * q * (2 * q) ** (b - 2) + b * singleton_weight * q ** (
            b - 1
        )
        miss = (F(100, 99) * q**b / eta) ** b
        surplus = (low / b - F(1, 100)) * (1 - dis - eta - F(65536) * high * miss / (2 * b)) - 1
        check(surplus > 0, "positive expected survivor surplus")
        floors = dict(
            zip(
                (r[0] for r in rows),
                map(F, (".0066", ".0060", ".0059", ".0039", ".0058", ".0031", ".5063")),
            )
        )
        check(surplus > floors[lower], "small-order table entry")
        windows.append(
            {
                "lower": exact(low),
                "upper": exact(high),
                "block_size": b,
                "reserve": exact(eta),
                "surplus": exact(surplus),
                "printed_surplus_lower": exact(floors[lower]),
                "disconnection_bound": exact(dis),
                "pair_probability_bound": exact(miss),
            }
        )


def density_localisation():
    """Relative losses, the denser random quotient, and the linked density test."""
    eta0 = F(1, 100000)
    # For the last large-order split, n/U may be arbitrarily close to one.
    contraction = F("0.8")
    check(contraction < F(".991") ** 24, "decay between successive split sizes")
    check(3 * eta0 / (1 - F(".991")) + F(".0001") < F(".0035"), "cumulative density loss")
    check(
        F(2, 3) + F(".001") < contraction and F(".75") + eta0 < contraction,
        "balanced split orders",
    )
    check(F(".8") < F(".90") ** 2, "separator series")
    check(
        exp_upper(U0) / 10**325 < F(".00001") and F(".00001") / (1 - F(".9")) <= F(".0001"),
        "all excluded orders with the enlarged localisation multiplier",
    )
    eventually(F(1, 2), U0, 10**5, 0)
    check(
        F(1, 4) <= F(5, 8) < F(3, 4) and F(3, 5) - F(1, 4) > F(1, 4),
        "expansion after pruning a forbidden set",
    )
    check(
        F(3, 5) - F(1, 4) > F(1, 4) and 4 * F(1, 512) < F(1, 4),
        "pruning cannot cross one quarter",
    )
    check(F(4, 3) + 1 < 4 and 2 * (1 + 5 * 4) < 64, "pruning and logarithmic diameter")
    check(
        F(1, 4) / 4 == F(1, 16) and F(1, 2) * F(99, 100) / 16 - F(8, 512) - F(1, 2000) > F(1, 100),
        "distinct surviving seed-block pairs",
    )
    check(1 + 2 * F(1, 2) + 1 <= 4, "second moment for two independent seed blocks")
    check(
        2 * (1024 * 64 * 100 * 30) ** 2 < 10**100 * eta0**16,
        "dense quotient contradicts Kostochka",
    )
    # For n<=P^4, U>=P and N>=n/2, a>=eta0^2 P^(-1/4).
    eventually(F(3, 8), U0, F(1024 * 64 * 60, 1) / eta0**5, 2)
    check(
        20 * U0 > (4 + F(1, 4)) * U0 + log_upper(1000 / eta0**2),
        "all-neighbour counter failure",
    )
    check(
        F(10**100, 120) * eta0 > 4 and F(10**100, 1) * eta0**12 > 10**18,
        "seed size and at least 100 blocks, uniformly in n/U",
    )
    check(
        F(".9965") * F("10.35") / 2 > F("5.15") and F(".9965") * F("13.1") / 2 > F("6.49"),
        "bounded junction and district entry",
    )
    check(
        F(".9965") * JUNCTION / 2 == F("5.15") and F(".9965") * DISTRICT / 2 == F("6.49"),
        "sharp prices at the stated retention",
    )
    RESULTS["localisation"] = {
        "retention": exact(F(".9965")),
        "summed_loss_upper": exact(3 * eta0 / (1 - F(".991")) + F(".0001")),
        "junction_intake": exact(JUNCTION),
        "district_density_intake": exact(DISTRICT),
    }
    # The 5.15 density-to-linked lemma.
    y = F("5.15")
    check(
        (y - 5) * (F(46, 3) - 2) >= 2 and y * y - 4 * y > (6 - y) ** 2,
        "minimum order and massed pair",
    )
    for x in (F(10), F(46, 3)):
        check(
            y * (x - 2) - (x * x / 4 + F(25, 3) + (x - 10) / 1000) > F("1.5"),
            "concave peeling surplus",
        )
    j = 10**9
    check(
        F(10 * j - 1) * F(1, 1000) / (F(46, 3) * j - 1) - F(1, 2 * j) >= F(1, 2000),
        "sample degree margin",
    )
    check(
        F(2, 2000**2 * 10) >= F(1, 20000000) and exp_lower(50) > 16 * j,
        "sample degree tail",
    )
    # Summing the four linear peeling bounds by integrating and charging right endpoints.
    check(
        F(9, 2) + (F(4**2 - 3**2, 6) + F(5, 3)) + (F(8**2 - 4**2, 4) + 4) + 10 == F(100, 3),
        "edge count through ten times the link order",
    )
    check(
        F(-3, 2) + F(1, 6) + 1 <= F(7, 6) and F(7, 6) + (F(46, 3) - 10) / 4 <= 3,
        "integer peeling endpoints",
    )


def structural():
    """Routing density, exception counts, and the costs of deleting paths."""
    check(exp_lower(3) > 20 and F(6400, 1296) > 3, "incidence constant")
    e = F(".002")
    check(
        F("1.005") / 1000 / (F("1.005") - 1 - e) < F(".5")
        and 2000 * (F(6400**2) / e**2 + 2 / (e * U0)) < 3 * 10**16,
        "path incidence exceptions",
    )
    check(F("16.08") - 2 * F("7.53") == F("1.02"), "history peeling at 16.08")
    check(F("5.28") - 2 * F("2.01") > F("1.25"), "single-path peeling margin")
    check(6400**2 / F(".02") ** 2 + F(101, U0) < 11 * 10**10, "relative core size")
    mu, ell = F("6.49"), F("2.11")
    check(
        mu >= 2 * ell and mu**2 - 2 * mu * ell > (2 * F("5.12") - mu) ** 2,
        "density of district core",
    )
    check(
        1 / (1 + 2 * F("5.15")) == F(10, 113) > F(2, 27) and 1 / (1 + 2 * F("5.25")) == F(2, 23),
        "critical connectivity",
    )
    check(
        F(16, 3) ** 2 - 4 * F(16, 3) == (8 - F(16, 3)) ** 2 and (F(16, 3) - 5) * 6 == 2,
        "massed core",
    )
    check(
        F(2) * F("1.005") + F(".01") < F("7.53") and 3 * F("1.005") < F("6.03"),
        "single linkage costs",
    )
    check(F(".01") * F(200) > 1 and F("1.01") + F(".01") < F("1.03"), "boundary allowance")
    check(6400**2 / F(".01") ** 2 + F(200, U0) < 5 * 10**11, "boundary exceptional set")
    check(
        2 * F("92") < 200 and 2 * F(1, 10**8) + F(4, 10**10) < F(".001"),
        "head reserve tails",
    )
    eventually(1, U0, 10**16, 2)
    eventually(F(1, 10), U0, 10**8, 0)
    # Additive allowances are measured in units of the parent label count.
    check(
        24 * 20000 * (U0 + 6) / exp_lower(U0) < F(".0001")
        and (1000 + (500 + 28 + 20) * 10) / exp_lower(U0) < F(".015"),
        "ceilings and logarithmic intakes",
    )
    check(
        exp_lower(U0) > 23 * 10**9 and 2 * (exp_upper(U0) + 1) < exp_lower(755),
        "critical and finite-base ranges",
    )


@lru_cache(None)
def private_cost(y, p, mode):
    """Cost Q for a small set, with upper tangents at four rational abscissae."""
    y, p = F(y), F(p)
    if not y:
        return F(0)
    b = y / p
    candidates = [y, (y + p) / 2, max(y / 2, y / 3 + p)]
    # Tangents to the concave logarithm. At y<=2p they dominate y.
    for v in (4, 8, 16, 32):
        candidates.append(p * (2 * (1 + log_upper(F(v, 2))) + 2 * (b - v) / v))
    if mode == "C":
        candidates.append((y + 3 * p) / 4)
    if mode == "L":
        bkt = (y + 3 * p) / 4
        candidates.append(max(bkt, (y + bkt) / 3))
    return min(candidates)


SIGMAS = (4, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128)
ORDINARY_ROWS = (
    (F("4.5"), F(".25")),
    (F(5), F(".125")),
    (F("5.5"), F(".0625")),
    (F("6.25"), F(1, 28)),
    (F(113, 16), F(0)),
    (F(8), F(0)),
)
PAD = F(".015")


@lru_cache(None)
def reserved_cost(mode, k, p, sigma):
    k, p = F(k), F(p)
    # Monotone right Riemann sums enclose even a kink between two grid points.
    count = 128
    return (
        2 * k
        + sum(
            min(y, F(sigma, sigma - 1) * private_cost(y, p, mode))
            for y in (k * i / count for i in range(1, count + 1))
        )
        / count
        + F(".001")
    )


def extraction(mode, k, p, names):
    """Least applicable connected-witness price E at the specified intake."""
    k, p = F(k), F(p)
    if mode == "C":
        prices = [2 * k] if names > F(49, 16) * k + PAD else []
        prices.extend(
            k / 2 + 3 * p / 4 + c * k + F(".001")
            for intake, c in ORDINARY_ROWS
            if names > intake * k + PAD
        )
    else:
        prices = [F("2.5") * k] if names > 4 * k + PAD else []
        prices.extend(reserved_cost(mode, k, p, s) for s in SIGMAS if names > (s + 2) * k + PAD)
    return min(prices) if prices else None


# Bounds for arbitrary footprint size use an additional one-stage list estimate.
BETA = F(4, 25)
RANK = F(68, 25)
OFF_DESIGNS = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 19, 23, 27, 32, 37, 43, 49, 59, 67, 79, 97, 113)
ON_DESIGNS = (5, 8, 16, 32, 64)
ON_SPEEDS = tuple(map(F, ("1.89", "2.12", "2.82", "4", "5.68")))
SMALL = {"C": F("9.95"), "L": F("9.96"), "P": F("23.55")}


@lru_cache(None)
def ln_up(v):
    """Upper log on a 10^-10 grid, certified using the rational exp enclosure."""
    v = F(v)
    if v == 1:
        return F(0)
    if v < 1:
        raise ValueError("only arguments at least one are used")
    scale = 10**10
    lo, hi = 0, int(log_upper(v) * scale) + 2
    while hi - lo > 1:
        m = (lo + hi) // 2
        if exp_lower(F(m, scale)) >= v:
            hi = m
        else:
            lo = m
    return F(hi, scale)


def plane(d):
    return d * d + d + 1


def load(d):
    return F(d + 1, plane(d))


def small_graph():
    k = F("1.55")
    # All bounds use w = (d+1)H/q, q*rho = beta, v = 2.72w.
    check(k * BETA < F(".249"), "cut size mean")
    check(
        (F(1) - F(".999") * F(".001")) >= exp_upper(F("-.001")),
        "chord inequality for the stopped capital",
    )
    check(RANK - 2 * F(".251") > F("2.215"), "local witness after extraction")
    check(F(49, 16) * F(".251") < RANK, "fractional extraction intake")
    check(F(13) * BETA < F("2.09") < F("2.215"), "dense leaf degeneracy test")
    check(F(".999") * F(".200") - F("2.215") * BETA / 2 > F(".02"), "private dual coin loss")
    check(F("2.215") - F(".200") > F("2.01"), "private model has enough labels")
    check(2 * F(".17") + 1 / k < 1 and 1 - F(".17") - 1 / k > F(".18"), "objects surviving the cut")
    check(
        13 * F(".83") / 2 > F(21, 4) and k * F(".83") > 1,
        "surviving junction and outside neighbours",
    )
    for d in OFF_DESIGNS + ON_DESIGNS:
        factors = [
            p for p in range(2, d + 1) if d % p == 0 and all(p % i for i in range(2, isqrt(p) + 1))
        ]
        check(d == 1 or len(factors) == 1, "prime-power designs or triangle")

    schedules = RESULTS["sampling_schedules"] = {"offline": [], "online": []}
    r, previous, offline = F(2), F(1), F(0)
    for d in OFF_DESIGNS + (128,):
        rho = BETA / plane(d)
        log_ratio = ln_up(previous / rho)
        schedules["offline"].append(
            {
                "order": d,
                "rank_per_P": exact(r),
                "target": exact(rho),
                "log_ratio_upper": exact(log_ratio),
                "quota_per_P_upper": exact(F(1001, 999) * r * log_ratio),
            }
        )
        offline += r * log_ratio
        previous, r = rho, RANK * load(d)
    # q(2d)/q(d)<4 and load(d)<1/d.
    offline += 2 * RANK / 128 * ln_up(F(4))
    rate = F(1001, 999)
    ordinary = rate * offline + F(1, 50000) + F(1, 10**7)
    listing = F("1.001") * ordinary + F(1, 10**7)
    check(ordinary < SMALL["C"] and listing < SMALL["L"], "cumulative offline budgets")

    mass, duration, prev_speed, service = (F(0),) * 4
    previous, r = F(1), F(2)
    for d, speed in zip(ON_DESIGNS + (256,), ON_SPEEDS + (F("9.33"),)):
        rho = BETA / plane(d)
        probability = r * (speed - prev_speed) / F("4.86")
        service += probability / (F("1.001") * r)
        check(
            service == speed / (F("4.86") * F("1.001")) and service < 1 / (F("1.001") * r),
            "telescoped per-mark marginal and capital bound",
        )
        log_ratio = ln_up(previous / rho)
        schedules["online"].append(
            {
                "order": d,
                "rank_per_P": exact(r),
                "target": exact(rho),
                "speed": exact(speed),
                "label_probability": exact(probability),
                "service_times_P": exact(service),
                "quota_per_P_upper": exact(log_ratio / (F(".999") * service)),
            }
        )
        mass += r * (speed - prev_speed)
        duration += log_ratio / speed
        previous, r, prev_speed = rho, RANK * load(d), speed
    # At 1024 the speed increases by 9.33. Later increments double while ranks quarter.
    mass += 2 * RANK * F("9.33") / 256
    duration += ln_up(F(16)) / F("9.33")
    check(mass < F("4.86") * F(".996"), "cleanup probability at least .004")
    schedules["tails"] = {
        "offline_unscaled_cost_upper": exact(2 * RANK * ln_up(4) / 128),
        "online_unnormalised_mass_upper": exact(2 * RANK * F("9.33") / 256),
        "online_duration_upper": exact(ln_up(16) / F("9.33")),
        "online_cleanup_probability_lower": exact(1 - mass / F("4.86")),
        "offline_cleanup_cost": exact(F(1, 50000)),
        "online_cleanup_cost": exact(F(1, 200)),
    }
    painting = rate * F("4.86") * duration + F(1, 200) + F(1, 10**7)
    check(painting < SMALL["P"], "nested online offer budget")
    # The first design has the smallest ambient k >= 3.1 H.
    # r>.00001 H/u and w>r/12 for consecutive ratios <=4, including the first.
    eventually(F(1), U0, 10**17, 2)
    eventually(F(1, 5), U0, 10**26, 4)
    eventually(F(3, 5), U0, 10**38, 5)
    check(F(".001") / (3 * 10**6 * 12) > F(1, 10**13), "single-test exponent")
    for ds in (OFF_DESIGNS + (128, 256), ON_DESIGNS + (256, 1024)):
        prev_q, r = None, F(2)
        for d in ds:
            check(load(d) > r / 12 and d <= 20 / r, "uniform mesh and tail scales")
            if prev_q:
                check(F(plane(d), prev_q) > F("1.1"), "minimum list allotment")
            prev_q, r = plane(d), RANK * load(d)
    # All later meshes double (offline) or quadruple (online); the floor of the
    # stop order follows from r_{i+1}/P < 2.72/d_i.
    check(2**35 > 10**7 * U0 and 25 + 35 < U0, "number of stages at the starting order")
    check(
        exp_lower(F(".2") * U0) > 4 * U0 * 3 * 4 and F(".2") * U0 > 1,
        "logarithm of the fixed leaf failure inverse is below 3u",
    )
    check(
        2 * (2 * 10**6) ** 2 < 10**13 and exp_upper(F(".05")) < F(11, 10),
        "design envelope and minimum nonzero list quota",
    )
    return ordinary, listing, painting


def districts():
    tau, mult = F(1, 40000), 10**91
    check(
        F(".8") < F(".991") ** 24 and 1 - F(".0001") - 3 * tau / (1 - F(".991")) > F(".9915"),
        "retention .9915",
    )
    check(2 * (6553600 * 30) ** 2 < mult * tau**16, "relative localisation multiplier")
    check(mult * tau / 120 > 4 and mult * tau**12 > 10**18, "seed and quotient floors")
    eventually(F(3, 8), U0, 65536 * 60 / tau**5, 2)
    check(F(".9915") * F("13.1") / 2 > F("6.49"), "13.1 district intake")
    check(F(".0035") * F("4.49") / 2 > F(30, 5000), "sampled clique minor")
    check((1 - 2 * F(".008")) * F("5.12") > 5 * (1 + F(".001")), "density left for the extra pairs")
    check(
        F(".98") * F("2.1") > 2 * (1 + F(".001"))
        and 2 * F(".008") < F(".02")
        and 1 - F(".008") - F(".98") > F(".01"),
        "cut certificate for the district",
    )
    check(
        F(".0015") ** 2 / (2 * F(".005")) > F(1, 10000)
        and F(".003") ** 2 / (2 * (F(".005") + F(".003") / 3)) > F(1, 10000),
        "binomial sample margins",
    )
    eventually(1, U0, 10**101, 5)
    check(91 * 7 * 10**8 * 10**8 * (10**91 + 10**18) < 10**110, "history including priorities")
    eventually(F(2, 5), U0, 2 * 10**110, 5)
    check(2 * F(5001) ** 2 < 10**8, "all scheduled district rounds")
    check(
        10004**2 < 2 * 10**8 and 1 + F(6400**2) * 2500 * U0 + 100 < 11 * 10**10 * U0,
        "district round count and the 0.02 incidence enlargement",
    )
    check(
        (11 * 10**10)
        * (
            91 * (10**8 * 10**91 + 8 * 10**8 + 7 + (3 * 10**8 + 1) * 3 * 10**16)
            + 5 * 10**11 * 24
            + 200 * 12**2
        )
        < 2 * 10**112,
        "full history with old priorities and relative-degree core",
    )
    check(
        (11 * 10**10) * (10**100 + 12 * (3 * 10**16 + 4) + 5 * 10**11 * 24 + 200 * 12**2)
        < 2 * 10**112,
        "one junction after the same boundary enlargement",
    )
    eventually(F(2, 5), U0, 2 * 10**112, 5)
    check(F(1, 5000) - F(2, 10002) > F(1, 10**8), "two balanced groups fit district rank")
    check(
        (F("5.28") - F("4.02") - F("1.25")) * exp_lower(U0) > 4, "density of the single-family core"
    )
    for t in range(3, 12):
        check(6 * t <= F("10.3") * (t - 1) + t, "ordered linkage and junction degeneracy")
    check(
        4 * (201 * 10**91 + 2) * 4 < 10**96 and 10**96 * 10**5 <= 10**101,
        "simultaneous sample and cut test counts in the district",
    )
    check(
        F(".992") * F("6.49") > 2 + F(".002") and F(2, 10002) < F(1, 5000),
        "district free neighbours and group rounding",
    )
    check(
        F(40000, 1) ** 16 * 2 * (6553600 * 30) ** 2 < 10**91,
        "new localisation constant at the numerical cutoff",
    )
    # A single bounded junction uses the original, sharper retention.
    eventually(F(2, 5), U0, 2 * 10**109, 4)


def boundary_rows():
    # Cubic Bernstein certificates for the lower intake rows, including the zero-loss endpoint.
    reported = map(F, ("284243/1638400", "6683/393216", "36019/4915200", "0"))
    minima_record = RESULTS["ordinary_boundary_polynomials"] = {}
    for (A, c), minimum in zip(ORDINARY_ROWS[:3] + (ORDINARY_ROWS[4],), reported):

        def polynomial(z):
            y = A - 2 + z
            return (F(".99") * y - 1) * (z / 4 + c) * (y - z / 4 - c) - z * y

        mins = []
        for i in range(32):
            v = [polynomial(F(3 * i + j, 48)) for j in range(4)]
            left_coeff = 27 * v[1] - 8 * v[0] - v[3]
            right_coeff = 27 * v[2] - v[0] - 8 * v[3]
            mins.append(
                min(
                    v[0],
                    (2 * left_coeff - right_coeff) / 18,
                    (2 * right_coeff - left_coeff) / 18,
                    v[3],
                )
            )
        check(min(mins) == minimum >= 0, "Bernstein intake and table")
        check(A - 2 - c >= 2, "primary colours fit")
        minima_record[exact(A)] = {"extra": exact(c), "bernstein_minimum": exact(min(mins))}
    check(
        (F(7, 6) ** 3 / 2) ** 128 < F(1, 2) and ((F(89, 85) ** 7) * F(5, 6) ** 2) ** 64 < F(1, 2),
        "two reserve tails",
    )
    check(
        F(295, 2744) - F(179, 784) ** 2 / (4 * F(15, 112)) == F(3359, 329280) > 0,
        "6.25 intake polynomial",
    )
    minima_record["25/4"] = {"extra": "1/28", "quadratic_minimum": "3359/329280"}
    minima_record["8"] = {"extra": "0", "allowed_fraction": "2/3"}
    check(F(20000, 5000) >= 4 and exp_lower(1) > 2, "union of forbidden lists")
    eventually(F(1, 2), U0, 10**9, 1)
    # Rounding the additive constant, from H>exp(755) and A0=ceil(exp(735)).
    check(
        (1000 + F(1500) / exp_lower(U0)) / (exp_lower(20) - 1 / exp_lower(U0)) < F(".000003"),
        "conversion to actual Hadwiger number",
    )
    check(
        exp_lower(1) > 2 and exp_upper(1) < 3 and 2 * F("47.39") + 3 * 12 < 1000,
        "base of rooted induction",
    )


def cut_examples():
    """Exhaust the two-neighbourhood crossing certificate up to five vertices."""
    graph_count = 0
    connected_count = 0
    for n in range(2, 6):
        full = (1 << n) - 1
        bits = [1 << i for i in range(n)]
        pop = [bin(i).count("1") for i in range(full + 1)]
        edges = [(i, j) for i in range(n) for j in range(i)]
        for mask in range(1 << len(edges)):
            graph_count += 1
            adj = [0] * n
            for j, (u, v) in enumerate(edges):
                if mask & (1 << j):
                    adj[u] |= bits[v]
                    adj[v] |= bits[u]

            def neighbourhood(U):
                neighbours = 0
                for v in range(n):
                    if bits[v] & U:
                        neighbours |= adj[v]
                return neighbours

            nb = [neighbourhood(U) for U in range(full + 1)]
            conn = n - 1
            for U in range(1, full):
                boundary = nb[U] & ~U
                if (U | boundary) != full:
                    conn = min(conn, pop[boundary])
            if not conn:
                continue
            connected_count += 1
            unions = set(nb)
            for D1 in unions:
                for D2 in unions:
                    k = min(conn, pop[D1], pop[D2])
                    left = D1 & ~D2
                    right = D2 & ~D1
                    singles = pop[full ^ (left | right)]
                    if singles >= k:
                        continue
                    # Enumerate which left vertices cover crossing edges.
                    # Their uncovered neighbours are then forced into the right cover.
                    free = left
                    while True:
                        cover = pop[left ^ free] + pop[nb[free] & right]
                        check(cover + singles >= k, "two-neighbourhood certificate")
                        if not free:
                            break
                        free = (free - 1) & left

    check(
        (graph_count, connected_count) == (1098, 771),
        "complete graph enumeration through order five",
    )
    RESULTS["cut_examples"] = {"labelled_graphs": graph_count, "connected": connected_count}


FINITE_WINDOWS = {
    400: (
        "19.38",
        (
            ("9.1", "0.03", 9, "0.00281"),
            ("11.1", "0.23", 11, "0.00466"),
            ("12.1", "0.45", 12, "0.00483"),
            ("12.7", "0.57", 12, "0.04606"),
            ("13.1", "0.76", 13, "0.0042"),
            ("13.4", "0.89", 13, "0.02437"),
            ("14.1", "1.18", 14, "0.00433"),
            ("14.3", "1.32", 14, "0.01707"),
            ("14.7", "1.44", 14, "0.03921"),
            ("15.1", "1.69", 15, "0.00403"),
            ("15.3", "1.87", 15, "0.01507"),
            ("15.6", "2.01", 15, "0.03326"),
            ("16.0", "2.13", 15, "0.05429"),
            ("16.1", "2.28", 16, "0.00353"),
            ("16.2", "2.43", 16, "0.00884"),
            ("16.4", "2.59", 16, "0.02015"),
            ("16.7", "2.74", 16, "0.03711"),
            ("17.1", "2.95", 17, "0.00317"),
            ("17.2", "3.15", 17, "0.00874"),
            ("17.4", "3.34", 17, "0.01944"),
            ("17.6", "3.46", 17, "0.02916"),
            ("17.9", "3.61", 17, "0.04502"),
            ("18.2", "3.93", 18, "0.00813"),
            ("18.3", "4.06", 18, "0.01324"),
            ("18.5", "4.23", 18, "0.02277"),
            ("18.7", "4.36", 18, "0.03236"),
            ("19.0", "4.52", 18, "0.04648"),
            ("19.2", "4.76", 19, "0.00731"),
            ("19.3", "4.91", 19, "0.01193"),
        ),
        (
            ("19.38", "26.17", 19, 4, "0.01828"),
            ("26.17", "34.01", 25, 7, "0.00957"),
            ("34.01", "36.36", 26, 8, "0.01851"),
            ("36.36", "37.62", 27, 8, "0.01326"),
            ("37.62", "38.52", 28, 8, "0.00742"),
            ("38.52", "38.78", 28, 8, "0.00896"),
        ),
    ),
    500: (
        "20.68",
        (
            ("10.1", "0.03", 10, "0.00076"),
            ("12.1", "0.22", 12, "0.00375"),
            ("13.1", "0.42", 13, "0.00413"),
            ("13.9", "0.54", 13, "0.05009"),
            ("14.1", "0.71", 14, "0.00446"),
            ("14.5", "0.83", 14, "0.02684"),
            ("15.1", "1.08", 15, "0.00383"),
            ("15.3", "1.2", 15, "0.01526"),
            ("15.8", "1.33", 15, "0.04406"),
            ("16.1", "1.54", 16, "0.00343"),
            ("16.3", "1.71", 16, "0.01501"),
            ("16.7", "1.85", 16, "0.03585"),
            ("17.1", "2.09", 17, "0.00324"),
            ("17.2", "2.22", 17, "0.00819"),
            ("17.4", "2.36", 17, "0.01902"),
            ("17.7", "2.48", 17, "0.03304"),
            ("18.1", "2.71", 18, "0.00289"),
            ("18.2", "2.88", 18, "0.00782"),
            ("18.4", "3.05", 18, "0.01802"),
            ("18.7", "3.2", 18, "0.03196"),
            ("19.0", "3.32", 18, "0.04656"),
            ("19.2", "3.61", 19, "0.00737"),
            ("19.3", "3.73", 19, "0.01243"),
            ("19.5", "3.88", 19, "0.02161"),
            ("19.8", "4.04", 19, "0.03484"),
            ("20.1", "4.17", 19, "0.04779"),
            ("20.2", "4.41", 20, "0.00719"),
            ("20.3", "4.54", 20, "0.01164"),
            ("20.5", "4.72", 20, "0.02082"),
        ),
        (
            ("20.68", "27.01", 20, 4, "0.03118"),
            ("27.01", "34.99", 26, 7, "0.02753"),
            ("34.99", "38.68", 29, 9, "0.01044"),
            ("38.68", "39.84", 30, 9, "0.00725"),
            ("39.84", "40.64", 30, 9, "0.01361"),
            ("40.64", "41.25", 31, 9, "0.00619"),
            ("41.25", "41.38", 31, 9, "0.00682"),
        ),
    ),
    650: (
        "22.48",
        (
            ("11.1", "0.02", 11, "8e-05"),
            ("13.1", "0.17", 13, "0.00332"),
            ("14.1", "0.33", 14, "0.00441"),
            ("15.1", "0.55", 15, "0.00339"),
            ("15.7", "0.67", 15, "0.03645"),
            ("16.1", "0.86", 16, "0.00361"),
            ("16.5", "0.99", 16, "0.02318"),
            ("17.1", "1.24", 17, "0.00308"),
            ("17.3", "1.37", 17, "0.01376"),
            ("17.8", "1.5", 17, "0.03957"),
            ("18.1", "1.71", 18, "0.00302"),
            ("18.3", "1.87", 18, "0.0124"),
            ("18.7", "2.01", 18, "0.03081"),
            ("19.1", "2.25", 19, "0.00275"),
            ("19.2", "2.38", 19, "0.00722"),
            ("19.4", "2.51", 19, "0.01628"),
            ("19.7", "2.63", 19, "0.02954"),
            ("20.1", "2.86", 20, "0.00249"),
            ("20.2", "3.03", 20, "0.00714"),
            ("20.4", "3.19", 20, "0.01641"),
            ("20.7", "3.33", 20, "0.02893"),
            ("21.1", "3.53", 21, "0.00221"),
            ("21.2", "3.74", 21, "0.00671"),
            ("21.4", "3.93", 21, "0.0156"),
            ("21.6", "4.05", 21, "0.02412"),
            ("21.9", "4.19", 21, "0.03686"),
            ("22.2", "4.51", 22, "0.00633"),
            ("22.3", "4.63", 22, "0.01021"),
        ),
        (
            ("22.48", "28.59", 22, 5, "0.02018"),
            ("28.59", "35.88", 28, 7, "0.01887"),
            ("35.88", "41.64", 32, 10, "0.01525"),
            ("41.64", "42.66", 33, 10, "0.00935"),
            ("42.66", "43.4", 34, 11, "0.00466"),
            ("43.4", "43.99", 34, 10, "0.00757"),
            ("43.99", "44.43", 34, 10, "0.01075"),
            ("44.43", "44.72", 34, 10, "0.01346"),
            ("44.72", "44.91", 35, 11, "0.00446"),
            ("44.91", "44.98", 35, 11, "0.00471"),
        ),
    ),
    760: (
        "23.68",
        (
            ("12.1", "0.03", 12, "0.0004"),
            ("14.1", "0.18", 14, "0.00235"),
            ("15.1", "0.34", 15, "0.00382"),
            ("16.1", "0.56", 16, "0.00365"),
            ("16.8", "0.68", 16, "0.04128"),
            ("17.1", "0.85", 17, "0.00324"),
            ("17.5", "0.98", 17, "0.02456"),
            ("18.1", "1.21", 18, "0.0027"),
            ("18.3", "1.33", 18, "0.01212"),
            ("18.8", "1.45", 18, "0.03532"),
            ("19.1", "1.66", 19, "0.00278"),
            ("19.3", "1.81", 19, "0.01177"),
            ("19.7", "1.94", 19, "0.02977"),
            ("20.1", "2.17", 20, "0.00244"),
            ("20.2", "2.3", 20, "0.00705"),
            ("20.4", "2.42", 20, "0.016"),
            ("20.8", "2.56", 20, "0.03342"),
            ("21.1", "2.75", 21, "0.00219"),
            ("21.2", "2.91", 21, "0.0065"),
            ("21.4", "3.06", 21, "0.01534"),
            ("21.7", "3.19", 21, "0.02743"),
            ("22.1", "3.4", 22, "0.00208"),
            ("22.2", "3.59", 22, "0.00621"),
            ("22.4", "3.76", 22, "0.0141"),
            ("22.6", "3.88", 22, "0.02314"),
            ("22.9", "4.0", 22, "0.03383"),
            ("23.2", "4.33", 23, "0.00593"),
            ("23.3", "4.45", 23, "0.01006"),
            ("23.5", "4.6", 23, "0.01772"),
        ),
        (
            ("23.68", "29.56", 23, 5, "0.02679"),
            ("29.56", "36.31", 29, 7, "0.01763"),
            ("36.31", "43.32", 34, 10, "0.01472"),
            ("43.32", "44.92", 35, 11, "0.01521"),
            ("44.92", "45.76", 36, 11, "0.00809"),
            ("45.76", "46.37", 36, 11, "0.01339"),
            ("46.37", "46.85", 37, 11, "0.00545"),
            ("46.85", "47.25", 37, 11, "0.00749"),
            ("47.25", "47.38", 37, 11, "0.00829"),
        ),
    ),
}


def finite_multilevel():
    """Clique-neighbour quantiles, fixed size samples conditioned from iid, exact powers."""
    lower_order = 65536
    correction = F("1.00004")
    profile = []
    RESULTS["finite_bridge"] = {}
    for endpoint, (d, cluster_rows, window_rows) in FINITE_WINDOWS.items():
        d = F(d)
        upper_h = exp_upper(endpoint + F(".001"))
        density = d + F(".01")
        constant = 2 * density + F(".01")
        check(
            (exp_lower(F(".001")) - 1) * exp_lower(endpoint) > 1,
            "excluded order includes h+1 at the endpoint",
        )
        check(
            2 * density * lower_order + 1 < constant * (lower_order - 1),
            "finite bridge division by the Hadwiger number",
        )

        def good(low, reserve, b, miss, disconnected):
            check(
                b <= low and F(lower_order, lower_order - 1) < correction,
                "finite block sampling depletion",
            )
            check(
                (correction * miss**b / reserve) ** b * upper_h < F(1, 20000),
                "missing good block pair",
            )
            surplus = 1 - b / low - disconnected - reserve - F(".001")
            check(surplus > 0, "finite multilevel block surplus")
            return surplus

        points, minima = [], []
        records = {"clusters": [], "windows": []}
        for order, common, b, reserve in cluster_rows:
            order, common, reserve = map(F, (order, common, reserve))
            miss = common / order
            # The two given positions are nonadjacent with probability <= q (no loops counted among missing).
            disc = comb(b, 2) * miss * (2 * miss) ** (b - 2)
            minima.append(good(order, reserve, b, miss, disc))
            check(
                not points or order > points[-1][0] and common > points[-1][1],
                "nested thresholds in the cluster test",
            )
            points.append((order, common))
            records["clusters"].append(
                {
                    "parameters": [exact(order), exact(common), b, exact(reserve)],
                    "missing_fraction": exact(miss),
                    "disconnection": exact(disc),
                    "surplus": exact(minima[-1]),
                    "surplus_lower": decimal_text(minima[-1], 12, False),
                }
            )
        previous = d
        for low, high, b, f, reserve in window_rows:
            low, high, reserve = map(F, (low, high, reserve))
            check(low == previous and high > low and 2 * f <= b, "contiguous multilevel windows")
            previous = high
            p, m = d / high, b - 2
            miss = 1 - p
            corr = F("1.002")
            check(
                corr * (1 - F(comb(m, 2), 1) / (low * lower_order - 2)) > 1,
                "conditioning sampled positions distinct",
            )

            @lru_cache(None)
            def h(a):
                return (1 - a / high) ** m

            best = F(0)
            for i in range(ceil(5 * points[-1][1]) + 1):
                base = F(i, 5)
                top = base + F(1, 5)
                old, partial = base, F(0)
                for nc, a in points:
                    if a <= base:
                        continue
                    x = max(F(0), d - nc - top)
                    partial += h(old + x) - h(a + x)
                    old = a
                best = max(best, partial + h(old))
            rho = min((2 * miss) ** m, corr * best)
            base_p = p - F(".00004")
            small = b * sum(
                F(comb(b - 1, i), i + 1) * base_p**i * (1 - base_p) ** (b - 1 - i)
                for i in range(f - 1)
            )
            disconnected = small + F(comb(b, 2), f * (b - f)) * miss * rho
            minima.append(good(low, reserve, b, miss, disconnected))
            check(b / (low * lower_order) < F(".00004"), "block degree domination margin")
            records["windows"].append(
                {
                    "parameters": [exact(low), exact(high), b, f, exact(reserve)],
                    "separation": exact(rho),
                    "disconnection": exact(disconnected),
                    "surplus": exact(minima[-1]),
                    "pair_separation_upper": decimal_text(rho, 12),
                    "disconnection_upper": decimal_text(disconnected, 12),
                    "surplus_lower": decimal_text(minima[-1], 12, False),
                }
            )
        check(previous == 2 * density, "whole minor-neighbourhood interval covered")
        check(
            max(2 * density, max(F(row[0]) + 1 for row in cluster_rows))
            / min(min(row[2] for row in cluster_rows), min(row[2] for row in window_rows))
            < 6,
            "number of blocks below 6H",
        )
        check(
            F(3, 20000) + F(".0008") < F(".001") and F(".0008") * lower_order > 2,
            "floor and bad pairs covered by finite surplus",
        )
        records.update(
            density=decimal_text(density, 2),
            coefficient=decimal_text(constant, 2),
            minimum_surplus=exact(min(minima)),
            minimum_surplus_lower=decimal_text(min(minima), 12, False),
        )
        RESULTS["finite_bridge"][str(endpoint)] = records
        profile.append((endpoint, constant, min(minima)))
    return profile


@lru_cache(None)
def cap_cost(mode, d):
    """Cost per excluded rank for a bounded induced graph of degeneracy <= dP."""
    d = F(d)
    if mode != "P":
        # Choose rho=2/d. The tested residual order has <(rho*d+.005)P predecessors.
        return F("1.001") * (F(1001, 999) * 2 * ln_up(d / 2) + 2 + F(".006")) + F(".003")
    # A short rational menu suffices. Only the minimum certified upper bound is used.
    costs = []
    for m in (40, 50, 64, 80, 100, 125, 160):
        early = F(1001, 999) * 2 * ln_up(F(m))
        late = d / m + F(".006")
        costs.append(F("1.001") * (sqrt_up(early) + sqrt_up(late)) ** 2 + F(".003"))
    return min(costs)


@lru_cache(None)
def new_q(mode, y):
    y = F(y)
    price = private_cost(y, 1, mode)
    if mode == "L" and y >= 6:
        price = min(
            price,
            F("1.001") * (F(1001, 999) * 2 * ln_up(y / F("4.8")) + F("2.25") + F(".01"))
            + F(".002"),
        )
    return price


@lru_cache(None)
def ordinary_leaf_cost(k, p, names):
    prices = [
        k / 2 + 3 * p / 4 + c * k + F(".001")
        for intake, c in ORDINARY_ROWS
        if names > intake * k + PAD
    ]
    return min(prices) if prices else None


@lru_cache(None)
def ordinary_secondary(k, p, family, size, upper_s):
    """Chromatic number of footprint plus the contracted prescribed stars."""
    if family == "overlap":
        return min(size * p + upper_s, (size * p + upper_s + 3 * p) / 4) + F(".001") * p
    if family == "history":
        return F("16.09") * p
    cap = (F("10.3") * (k - 1) + k + F(".03") + upper_s) / p
    return (max(F("5.28"), min(cap_cost("C", cap), SMALL["C"] + F(".001"))) + F(".002")) * p


def exact(value):
    value = F(value)
    return str(value)


def decimal_text(value, digits, upper=True):
    scale = 10**digits
    scaled = ceil(F(value) * scale) if upper else (F(value) * scale).__floor__()
    whole, tail = divmod(scaled, scale)
    return "{}.{:0{}d}".format(whole, tail, digits)


@lru_cache(None)
def star_intervals(k, p, names, family, size=0):
    """Eight closed intervals of |S|/n. Keep both strict polynomial tests."""
    k, p, names = map(F, (k, p, names))
    budget = names - F(".004")
    if budget <= 3 * k:
        return ()
    intervals = []
    for i in range(8):
        low, high = k * i / 4, k * (i + 1) / 4
        secondary = ordinary_secondary(k, p, family, size, high)
        allowed = F(".99") - k / (budget - high)
        room = budget - max(high, secondary) - F(".001")
        if min(allowed, room) <= 0:
            return ()
        debt = k * (2 * k - low) / allowed
        disc = room**2 - 4 * debt
        if disc <= 0:
            return ()
        scale = 10**8
        lower_root = F(isqrt(disc.numerator * scale**2 // disc.denominator), scale)
        repair = 2 * debt / (room + lower_root) + F(".001")
        polynomial_gap = repair * (room - repair) - debt
        palette_gap = budget - high - repair - secondary - F(".001")
        if min(polynomial_gap, palette_gap) <= 0:
            return ()
        intervals.append(
            (
                low,
                high,
                secondary,
                repair,
                polynomial_gap,
                palette_gap,
                secondary + repair + F(".002"),
            )
        )
    return tuple(intervals)


def star_price(k, p, names, family, size=0):
    rows = star_intervals(k, p, names, family, size)
    return max(row[-1] for row in rows) if rows else None


def joint_price(k, p, names, extraction_price, x):
    price = extraction_price + x * p
    if names > 6 * k + PAD and names - 3 * k - PAD > (x + F(".001")) * p:
        price = min(price, F("1.032") * p + (x + F(".002")) * p * names / (names - 3 * k - PAD))
    return price


def forces_junction(mode, names, bare, t, p):
    entry = JUNCTION * (t - 1) + PAD
    return bare > entry or (
        names > entry + F(".04")
        and names > 3 * t + p * cap_cost(mode, (entry + F(".01")) / p) + PAD
    )


def piece_price(mode, t, p):
    degeneracy = (F("10.3") * (t - 1) + t + F(".03")) / p
    bounded = min(cap_cost(mode, degeneracy), SMALL[mode] + F(".001"))
    return (max(F("5.28"), bounded) + F(".002")) * p


class Estimates(IntEnum):
    """Cumulative choices in the comparison of sufficient construction costs."""

    SEPARATE = 0
    PATH_ORDER = 1
    DISTRICT = 2
    GREEDY_TRANSFER = 3
    PROTECTED_TRANSFER = 4
    LEAF_DENSITY = 5
    LIST_PAINT_ROOT = 6
    LIST_CLEANUP = 7
    CUMULATIVE = 8
    HISTORY_PEEL = 9
    PIECE_STARS = 10
    OVERLAP_STARS = 11
    ORDINARY_ROOT = 12
    ORDINARY_DENSITY = 13


def child_charge(mode, order, estimates):
    t = order + 2
    if mode == "C":
        return F(0) if estimates >= Estimates.ORDINARY_ROOT else F(t, 2) + F("1.501")
    return F(0) if estimates >= Estimates.LIST_PAINT_ROOT else F(5 * t, 2)


def comparison_table():
    """Reconstruct each comparison with its own pair of induction hypotheses."""
    printed = (
        "67.584 87.993 130.724",
        "63.514 83.247 114.315",
        "58.812 83.247 114.315",
        "58.812 80.391 114.246",
        "58.812 80.236 110.798",
        "58.812 77.442 108.077",
        "58.812 75.736 106.658",
        "58.812 73.375 106.658",
        "58.695 73.264 95.097",
        "58.185 72.779 95.097",
        "56.792 72.779 95.097",
        "55.668 72.779 95.097",
        "54.808 72.779 95.097",
        "53.694 72.779 95.097",
    )
    rows = []
    for estimates, triple in zip(Estimates, printed):
        inputs = {}
        for mode, cap in zip(("C", "L", "P"), triple.split()):
            choices = []
            for dr in (2, 3, 4, 5, 7):
                extra = child_charge(mode, dr, estimates)
                R = grid_min(lambda n: can_supply(mode, dr, True, n, n + extra, estimates))
                if R is None:
                    continue
                for dt in (2, 3, 4, 5, 7):
                    B = grid_min(lambda n: can_supply(mode, dt, False, n, R + extra, estimates))
                    if B is not None:
                        choices.append((B, R, dr, dt))
            B, R, dr, dt = min(choices)
            if mode == "C" and estimates < Estimates.ORDINARY_ROOT:
                check(
                    R > 8 * (dr + 2) + PAD,
                    "supplied ordinary child can use the zero-extra-loss column",
                )
            check(B == F(cap), "comparison of construction costs")
            check(
                can_supply(mode, dr, True, R, R + child_charge(mode, dr, estimates), estimates)
                and can_supply(
                    mode, dt, False, B, R + child_charge(mode, dr, estimates), estimates
                ),
                "direct induction checks for comparison",
            )
            inputs[MODE[mode]] = {
                "outer": cap,
                "rooted": decimal_text(R, 3),
                "root_design": dr,
                "outer_design": dt,
            }
        rows.append({"estimates": estimates.name.lower(), "inputs": inputs})
    RESULTS["construction_comparison"] = rows


def ordinary_row(order, rooted, names, estimates):
    p, t, b = F(1 + rooted), F(order + 1 + rooted), F(order * (order + 1), 2)
    if rooted and estimates >= Estimates.ORDINARY_ROOT:
        e0 = ordinary_leaf_cost(t, p, names)
        if e0 is None:
            return None
        history = e0 + F("16.09") * p
        shared = star_price(t, p, names, "history")
        if shared is not None:
            history = min(history, shared)
    else:
        if not rooted and F(10, 113) * names <= t + PAD:
            return None
        e0, history = F(0), F("16.09") * p
    after = names - history
    probe = extraction("C", 2 * p, p, after)
    if probe is None or after - probe <= F("14.1") * p + PAD:
        return None
    clean = after - probe - (private_cost(b, 1, "C") + F(".001")) * p
    leaf = ordinary_leaf_cost(2 * p, p, after)
    shared = star_price(2 * p, p, after, "overlap", b)
    if (
        estimates >= Estimates.OVERLAP_STARS
        and leaf is not None
        and after - leaf > F("14.1") * p + PAD
        and shared is not None
    ):
        clean = max(clean, after - shared)
    entry = JUNCTION * (t - 1) + PAD
    if names - e0 <= entry:
        return None
    e2 = extraction("C", t, p, clean)
    if e2 is None:
        return None
    separate = piece_price("C", t, p)
    options = []
    if clean - e2 > entry:
        options.append(e2 + separate)
    leaf = ordinary_leaf_cost(t, p, clean)
    if leaf is not None and (
        clean - leaf > entry
        or (
            estimates >= Estimates.ORDINARY_DENSITY
            and forces_junction("L", clean, clean - leaf, t, p)
        )
    ):
        options.append(leaf + separate)
        shared = star_price(t, p, clean, "piece")
        if shared is not None:
            options.append(shared)
    if not options:
        return None
    return (names - e0, after, clean, clean - min(options))


@lru_cache(None)
def row(mode, order, rooted, names, estimates=Estimates.ORDINARY_DENSITY):
    """Bare host, after history, after overlap, and child input, in parent units."""
    names = F(names)
    if mode == "C" and estimates >= Estimates.PIECE_STARS:
        return ordinary_row(order, rooted, names, estimates)
    p, t, b = F(1 + rooted), F(order + 1 + rooted), F(order * (order + 1), 2)
    if estimates < Estimates.CUMULATIVE:
        x = F("30.792") if mode == "P" else F("16.422")
    else:
        peeling = F("16.09") if estimates >= Estimates.HISTORY_PEEL else F("16.36")
        x = max(peeling, SMALL[mode] + F(".001"))
    bare_root = rooted and (mode == "C" or estimates < Estimates.LIST_PAINT_ROOT)
    if bare_root or mode == "C":
        if not rooted and F(10, 113) * names <= t + PAD:
            return None
        e0, after = F(0), names - x * p
    else:
        e0 = extraction(mode, t, p, names)
        if e0 is None:
            return None
        after = names - joint_price(t, p, names, e0, x)
    e1 = extraction(mode, 2 * p, p, after)
    district = F("14.1") if estimates >= Estimates.DISTRICT else F(33)
    if e1 is None or after - e1 <= district * p + PAD:
        return None
    options = [after - e1 - (private_cost(b, 1, mode) + F(".001")) * p]
    if mode != "C" and t >= 2 * p and estimates >= Estimates.GREEDY_TRANSFER:
        if after > b * p + 6 * p + PAD:
            options.append(after - b * p - F(".005"))
        q = (
            new_q(mode, 2 * b)
            if estimates >= Estimates.LIST_CLEANUP
            else private_cost(2 * b, 1, mode)
        )
        if (
            estimates >= Estimates.PROTECTED_TRANSFER
            and after > 12 * p + PAD
            and after - 6 * p - PAD > (q + F(".002")) * p
        ):
            loss = (q + F(".003")) * p * after / (after - 6 * p - PAD) + F(".003") * p
            options.append(after - loss)
    clean = max(options)
    e2 = extraction(mode, t, p, clean)
    if e2 is None:
        return None
    entry = JUNCTION * (t - 1) + PAD
    for value, cost in ((names, e0), (clean, e2)):
        if value - cost <= entry and (
            mode == "C"
            or estimates < Estimates.LEAF_DENSITY
            or not forces_junction(mode, value, value - cost, t, p)
        ):
            return None
    debit = e2 + x * p if mode == "C" else joint_price(t, p, clean, e2, x)
    if estimates >= Estimates.PATH_ORDER:
        if estimates >= Estimates.CUMULATIVE:
            separate = piece_price(mode, t, p)
        else:
            local = cap_cost(mode, (F("10.3") * (t - 1) + t + F(".03")) / p)
            separate = (max(F("5.28"), local) + F(".002")) * p
        debit = min(debit, e2 + separate)
    return (names - e0, after, clean, clean - debit)


def grid_min(predicate):
    lo, hi = 0, 300000
    if not predicate(F(hi, 1000)):
        return None
    while hi - lo > 1:
        midpoint = (hi + lo) // 2
        if predicate(F(midpoint, 1000)):
            hi = midpoint
        else:
            lo = midpoint
    return F(hi, 1000)


def can_supply(mode, order, rooted, names, child, estimates=Estimates.ORDINARY_DENSITY):
    block = row(mode, order, rooted, names, estimates)
    return block is not None and block[-1] > child * load(order) + PAD


def record_stars(k, p, names, family, size=0):
    rows = star_intervals(k, p, names, family, size)
    if not rows:
        return None
    check(
        len(rows) == 8
        and rows[0][0] == 0
        and rows[-1][1] == 2 * k
        and all(u[1] == v[0] for u, v in zip(rows, rows[1:])),
        "entire separator range",
    )
    fields = ("left", "right", "secondary", "repair", "quadratic_slack", "palette_slack", "loss")
    for low, high, secondary, repair, poly, room, loss in rows:
        check(
            poly > 0 and room > 0 and low < high and loss == secondary + repair + F(".002"),
            "shared separator reserve on a closed interval",
        )
    return [dict(zip(fields, map(exact, r))) for r in rows]


def plane_certificates():
    designs = (2, 3, 4, 5, 7)
    expected = {
        "C": (3, "81.324", "53.694", "53.695", 4, "61.770"),
        "L": (4, "107.963", "72.779", "72.780", 5, "83.612"),
        "P": (5, "145.745", "95.097", "95.098", 5, "108.223"),
    }
    displayed = {
        ("C", True): ("77.323", "48.01835", "41.40072", "25.14846877", "25.03776924"),
        ("C", False): ("53.694", "37.60400", "34.31798", "25.03853737", "25.03776924"),
        ("L", True): ("93.80148", "67.26911", "54.77191", "25.72048506", "25.72047620"),
        ("L", False): ("61.28738", "51.47209", "45.66020", "25.72114623", "25.72047620"),
        ("P", True): ("128.97948", "88.63839", "71.45614", "28.22383309", "28.22370968"),
        ("P", False): ("81.09232", "65.00737", "56.82340", "28.22378322", "28.22370968"),
    }
    blocks = {}
    for mode, (order, R, B, uniform, one_order, one) in expected.items():
        R, B = F(R), F(B)
        choices = []
        for dr in designs:
            root = grid_min(lambda n: can_supply(mode, dr, True, n, n))
            if root is None:
                continue
            for dt in designs:
                outer = grid_min(lambda n: can_supply(mode, dt, False, n, root))
                if outer is not None:
                    choices.append((outer, root, dr, dt))
        check(min(choices) == (B, R, order, order), "rooted and outer designs")
        check(B + F(".000003") < F(uniform), "uniform coefficient after conversion")
        facts = {"uniform": uniform, "limsup_upper": decimal_text(B, 3), "design": order}
        for rooted, names in ((True, R), (False, B)):
            bare, after, clean, net = row(mode, order, rooted, names)
            need = R * load(order) + PAD
            check(net > need, "strict unrounded child inequality")
            check(load(order) > F(".101"), "positive child load with rounding room")
            cells = displayed[mode, rooted]
            for i, (value, cell) in enumerate(zip((bare, after, clean, net, need), cells)):
                check(
                    decimal_text(value, len(cell.split(".")[1]), upper=(i == 4)) == cell,
                    "directed rounding in the rooted and outer table",
                )
            record = {
                "printed_cells": list(cells),
                "input": decimal_text(names, 3),
                "bare_host": exact(bare),
                "after_history": exact(after),
                "after_overlap": exact(clean),
                "child_input": exact(net),
                "demand": exact(need),
                "available_lower": decimal_text(net, 8, False),
                "demand_upper": decimal_text(need, 8),
                "slack_lower": decimal_text(net - need, 10, False),
            }
            if mode == "C":
                p, t = F(1 + rooted), F(order + 1 + rooted)
                stars = {
                    "overlap": record_stars(2 * p, p, after, "overlap", F(order * (order + 1), 2)),
                    "piece": record_stars(t, p, clean, "piece"),
                }
                if rooted:
                    stars["history"] = record_stars(t, p, names, "history")
                check(
                    all(v is not None for v in stars.values()), "all ordinary footprint enclosures"
                )
                record["shared_reserve_intervals"] = stars
            facts["rooted" if rooted else "outer"] = record
        price = F(2) if mode == "C" else F(5, 2)
        choices = []
        for d in (2, 3, 4, 5, 7, 8, 9):
            low = grid_min(lambda n: can_supply(mode, d, False, n, 2 * n + price))
            if low is not None:
                choices.append((low, d))
        check(min(choices) == (F(one), one_order), "one-level design and grid intake")
        witness = F(one) - F(".000004")
        check(
            can_supply(mode, one_order, False, witness, 2 * witness + price)
            and witness + F(".000003") < F(one),
            "one-level bound including conversion",
        )
        facts["one_level"] = {
            "design": one_order,
            "grid": one,
            "input": decimal_text(witness, 6),
            "uniform": one,
        }
        blocks[MODE[mode]] = facts
    outer = blocks["ordinary"]["outer"]
    overlap = F(outer["after_history"]) - F(outer["after_overlap"])
    piece = F(outer["after_overlap"]) - F(outer["child_input"])
    check(overlap < F("3.286018") and piece < F("9.279446"), "winning ordinary debit enclosures")
    RESULTS["plane_bounds"] = blocks
    after = F(50) - F("16.09")
    separate = after - extraction("C", 2, 1, after) - private_cost(6, 1, "C") - F(".001")
    shared = after - star_price(F(2), F(1), after, "overlap", F(6))
    check(
        separate == F("29.908")
        and F("30.6197") < shared < F("30.619733") < F("31.0085") < 3 * JUNCTION,
        "order-three ordinary deficit at fifty",
    )
    RESULTS["order_three_at_50"] = {
        "after_history": exact(after),
        "separate": exact(separate),
        "shared": exact(shared),
        "bare_junction": exact(3 * JUNCTION),
        "intervals": record_stars(F(2), F(1), after, "overlap", F(6)),
    }


def explicit_examples():
    """Tiny exact marginal checks, independent of the analytic uniform estimates."""
    for q in range(2, 10):
        rho = BETA / q
        share = sum(F(comb(q - 1, c), c + 1) * rho**c * (1 - rho) ** (q - 1 - c) for c in range(q))
        check(share == (1 - (1 - rho) ** q) / (q * rho), "exact private tie share")
    previous = F(1)
    for d in OFF_DESIGNS:
        target = BETA / plane(d)
        check(
            target < previous and previous * (target / previous) == target,
            "cumulative survival ratios",
        )
        previous = target
    # The partition of the boundary uses endpoints that include s=0 and 2k.
    for k in map(F, (2, 4, 5)):
        check(sum(k / 4 for _ in range(8)) == 2 * k, "closed boundary interval cover")
    # Two outside connector types and distinct, nested inside-neighbour bounds.
    # Test the telescoping connector probability against all 9^4 ordered iid samples.
    from itertools import product

    denominator = 9
    outside_neighbours = {4: {0}, 5: {1, 2}, 6: {2, 3}}
    failures = 0
    for sample in product(range(denominator), repeat=4):
        selected = set(sample)
        if all(
            not (selected & neighbours)
            for v, neighbours in outside_neighbours.items()
            if v in selected
        ):
            failures += 1

    def missing(count):
        return F(denominator - count, denominator) ** 4

    upper = missing(2) + missing(3) - missing(4) + missing(3) - missing(4)
    check(F(failures, denominator**4) <= upper, "finite connector quantiles on all iid samples")
    # Status capital is continuous at a stage change, even for unequal quotas.
    a0, a1 = F(9, 10), F(3, 4)
    current = a0**3 * a1**2
    for factor in (a0, a0, a0, a1, a1):
        current /= factor
    check(current == 1, "continuity at a change of thinning threshold")


def check_schedules():
    bounds = small_graph()
    published = ("9.933394", "9.943328", "23.530806")
    for value, cap in zip(bounds, published):
        check(value < F(cap), "displayed upper endpoint of cumulative budgets")
    RESULTS["small_graph"] = {
        "log_rank_at_least": 735,
        "order_exponent": "7/5",
        "offline_prefix": list(OFF_DESIGNS),
        "offline_tail": "128 * 2^j",
        "online_prefix": list(ON_DESIGNS),
        "online_tail": "256 * 4^j",
        "online_speeds": [exact(g) for g in ON_SPEEDS],
        "speed_tail": "9.33 * 2^j",
        "upper_enclosures": {
            MODE[m]: {
                "exact_upper": exact(v),
                "printed_upper": cap,
                "coefficient": decimal_text(SMALL[m], 2),
            }
            for m, v, cap in zip(("C", "L", "P"), bounds, published)
        },
    }
    # Ranks decrease, so the cap on a combined pool is the cap at the last stage.
    for mesh in (OFF_DESIGNS + (128, 256), ON_DESIGNS + (256, 1024)):
        previous = F(2)
        for d in mesh:
            new = RANK * load(d)
            check(0 < new < previous, "strict rank decrease and monotone block caps")
            previous = new
    h = exp_lower(U0)
    eventually(F(4, 5), U0, 10**6, 1)
    check(10**6 * U0 / F(400) > 4 * U0 + 20, "exponent in the head test intersection")
    # exp(.8u)/400 > 4u+20 > log((2P+1)(90P+binom(90P,2))).
    check(3 * (90 + 90**2) * exp_upper(-20) < 1, "head failure less than the Markov mass")
    check(2 * (exp_upper(F(".05")) - 1 - F(".05")) < F(".003"), "small offline quota by degeneracy")
    check(F(2, 160) + F(".006") > F(".018"), "minimum late quota on the online menu")
    eventually(F(1), U0, 10**15, 2)
    check(
        2 * F("47.39") + 3 * 12 + 2 < 1000 and (1 - 3 * F(".008")) * exp_lower(U0) > 100,
        "finite reserve and integer slack",
    )
    check(
        12 * JUNCTION < 125 and 24 * (1 + 125 / F(".03")) < 10**6,
        "bounded size of the failing density core",
    )
    check(2 * F(".005") / (3 * 10**6) > F(1, 10**9), "bounded-degree predecessor tail")
    check(F("2.72") * 2 / 3 < 2 and F("1.55") * 2 > 3, "triangle start")
    check(
        F(".999") * F(".2") - F("2.215") * F(".16") / 2 > F(".02"),
        "dual mass and successful private models",
    )
    check(
        max((F("4.81") + 3) / 4, (5 * F("4.81") + 3) / 12) + 2 / h < F("2.26"),
        "single-stage list cleanup",
    )
    check(
        1 + F(6400**2) * 2500 * U0 + 100 < 11 * 10**10 * U0
        and 12 * 11 * 10**10 * U0 < exp_lower(F(".4") * U0),
        "critical cut fits the bounded graph",
    )
    RESULTS["routing"] = {
        "history_peeling": "16.08",
        "single_family_peeling": "5.28",
        "history_price": {"ordinary": "16.09", "list": "16.09", "paint": "23.551"},
        "district": {
            "retention": "0.9915",
            "tau": "1/40000",
            "order_multiplier": str(10**91),
            "sampling_probability": "0.005",
            "intake_per_rank": "13.1",
        },
        "junction": {
            "retention": "0.9965",
            "tau": "1/100000",
            "order_multiplier": str(10**100),
            "intake_per_link": exact(JUNCTION),
        },
        "ordinary_extraction": [[exact(a), exact(c)] for a, c in ORDINARY_ROWS],
    }
    RESULTS["small_h"] = [
        {"through": 33, "strict_coefficient": 10},
        {"through": 65535, "strict_coefficient": 20},
    ]


def finite_certificates():
    profiles = finite_multilevel()
    for (cutoff, coefficient, surplus), bound, wanted in zip(
        profiles, (".000295", ".000279", ".000172", ".000200"), ("38.79", "41.39", "44.99", "47.39")
    ):
        check(
            surplus > F(bound) and coefficient == F(wanted), "finite minimum and uniform multiplier"
        )
        RESULTS["finite_bridge"][str(cutoff)]["printed_surplus_lower"] = bound


def main():
    global CHECKS
    CHECKS = 0
    RESULTS.clear()
    sections = {}
    for name, work in (
        ("density localisation", density_localisation),
        ("routing", structural),
        ("cumulative schedules", check_schedules),
        ("districts", districts),
        ("boundary repair", boundary_rows),
        ("finite examples", explicit_examples),
        ("two-neighbourhood cut certificates", cut_examples),
        ("small excluded orders", small_density_bounds),
        ("telescoping density windows", finite_certificates),
        ("rooted, outer and one-level inequalities", plane_certificates),
        ("comparison of sufficient inputs", comparison_table),
    ):
        before = CHECKS
        work()
        sections[name] = CHECKS - before
    RESULTS["checks_by_section"] = sections
    RESULTS["checks_passed"] = CHECKS
    RESULTS["arithmetic"] = "Integer and rational tests with directed enclosures."
    data = json.dumps(RESULTS, sort_keys=True, indent=2, allow_nan=False) + "\n"
    target = Path(__file__).resolve().with_name("verification_results.json")
    with TemporaryDirectory(prefix=".bounds-", dir=str(target.parent)) as temp:
        file = Path(temp) / target.name
        file.write_bytes(data.encode("ascii"))
        file.replace(target)
    for mode, data in RESULTS["plane_bounds"].items():
        print(
            "{}  uniform {}  limsup {}  one level {}".format(
                mode, data["uniform"], data["limsup_upper"], data["one_level"]["uniform"]
            )
        )
    print("{} exact checks passed. Wrote {}.".format(CHECKS, target.name))


if __name__ == "__main__":
    main()
