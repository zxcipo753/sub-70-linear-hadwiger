#!/usr/bin/env python3
"""Exact arithmetic for clique-minor colouring bounds. Run with Python 3.8 or later."""

import ast
import json
import os
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, isqrt
from pathlib import Path
from tempfile import NamedTemporaryFile

GRID = 10**35
U0 = 735
RESULTS = {}
CHECKS = 0


def check(condition, message):
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


def eventually(rate, u, coeff, power):
    check(
        rate * u >= power and exp_lower(rate * u) > coeff * F(u) ** power,
        "monotone exponential envelope",
    )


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
            min(y, F(sigma, sigma - 1) * qprice(mode, y, p))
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
    check(
        (1 - 2 * F(".008")) * F("5.12") > 5 * (1 + F(".001")), "density left for the extra pairs"
    )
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
        (F("5.28") - F("4.02") - F("1.25")) * exp_lower(U0) > 4,
        "density of the single-family core",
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
        "district localisation multiplier",
    )
    # This polynomial is smaller than the history envelope.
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
    check(F(4, 17) + F(".01") < F(2, 7), "25/4 boundary tail")
    for z in (F(0), F(2)):
        w = z / 4
        check(8 - 2 + z - w >= 6 and z / 6 <= 2 * w / 3, "8 boundary column")
    check(F(1, 6) + F(".01") < F(1, 3), "8 boundary tail")
    minima_record["8"] = {"extra": "0", "allowed_fraction": "2/3"}
    check(len(minima_record) == len(ORDINARY_ROWS) == 6, "all six ordinary boundary columns")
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


FINITE_WINDOWS[620] = (
    "22.09",
    (
        ("11.1", "0.03", 11, "0.00043"),
        ("13.1", "0.21", 13, "0.00521"),
        ("14.1", "0.39", 14, "0.00543"),
        ("15.1", "0.64", 15, "0.00452"),
        ("15.7", "0.77", 15, "0.04028"),
        ("16.1", "0.98", 16, "0.00454"),
        ("16.5", "1.12", 16, "0.02595"),
        ("17.1", "1.40", 17, "0.00421"),
        ("17.3", "1.53", 17, "0.01562"),
        ("17.8", "1.67", 17, "0.04263"),
        ("18.1", "1.90", 18, "0.00386"),
        ("18.3", "2.07", 18, "0.01479"),
        ("18.7", "2.22", 18, "0.03531"),
        ("19.1", "2.48", 19, "0.00365"),
        ("19.2", "2.61", 19, "0.00872"),
        ("19.4", "2.74", 19, "0.01802"),
        ("19.7", "2.87", 19, "0.03249"),
        ("20.1", "3.13", 20, "0.00342"),
        ("20.2", "3.29", 20, "0.00839"),
        ("20.4", "3.45", 20, "0.01781"),
        ("20.7", "3.60", 20, "0.03116"),
        ("21.1", "3.85", 21, "0.00332"),
        ("21.2", "4.03", 21, "0.00784"),
        ("21.4", "4.22", 21, "0.01692"),
        ("21.6", "4.35", 21, "0.02632"),
        ("21.9", "4.49", 21, "0.03832"),
        ("22.2", "4.83", 22, "0.00743"),
        ("22.3", "4.95", 22, "0.01154"),
    ),
    (
        ("22.09", "27.90", 22, 4, "0.00281"),
        ("27.90", "35.07", 27, 5, "0.03031"),
        ("35.07", "40.83", 31, 9, "0.02211"),
        ("40.83", "41.86", 32, 10, "0.01343"),
        ("41.86", "42.66", 33, 10, "0.00693"),
        ("42.66", "43.25", 33, 10, "0.01119"),
        ("43.25", "43.64", 34, 10, "0.00429"),
        ("43.64", "43.97", 34, 10, "0.00556"),
        ("43.97", "44.20", 34, 10, "0.00664"),
    ),
)


def finite_multilevel():
    """Clique-neighbour quantiles, fixed size samples conditioned from iid, exact powers."""
    lower_order = 65536
    correction = F("1.00004")
    profile = []
    RESULTS["finite_bridge"] = {}
    for endpoint, (d, cluster_rows, window_rows) in sorted(FINITE_WINDOWS.items()):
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
def ordinary_leaf_cost(k, p, names):
    prices = [
        k / 2 + 3 * p / 4 + c * k + F(".001")
        for intake, c in ORDINARY_ROWS
        if names > intake * k + PAD
    ]
    return min(prices) if prices else None


def exact(value):
    value = F(value)
    return str(value)


def decimal_text(value, digits, upper=True):
    scale = 10**digits
    scaled = ceil(F(value) * scale) if upper else (F(value) * scale).__floor__()
    whole, tail = divmod(scaled, scale)
    return "{}.{:0{}d}".format(whole, tail, digits)


def plane(d):
    return d * d + d + 1


def design(d):
    if isinstance(d, tuple):
        # Every pair of v groups is a piece.
        v = d[0]
        return (v, comb(v, 2), F(2, v), v - 1)
    q = plane(d)
    return (q, q, F(d + 1, q), d + 1)


@lru_cache(None)
def log_bounds(value):
    """Atanh series after dyadic reduction, with geometric tail."""
    value = F(value)
    if value < 1:
        lo, hi = log_bounds(1 / value)
        return -hi, -lo
    if value == 1:
        return F(0), F(0)
    if value > 2:
        shift = value.numerator.bit_length() - value.denominator.bit_length()
        if value < 2**shift:
            shift -= 1
        lo, hi = log_bounds(value / 2**shift)
        a, b = log_bounds(F(2))
        return lo + shift * a, hi + shift * b
    x = (value - 1) / (value + 1)
    # Every product is enclosed on the grid, keeping large input fractions small.
    scale = 10**16
    xl = (x * scale).__floor__()
    xu = ceil(x * scale)
    lower, upper = xl, xu
    sl = su = 0
    for j in range(17):
        sl += 2 * lower // (2 * j + 1)
        su += ceil(F(2 * upper, 2 * j + 1))
        lower = lower * xl * xl // scale**2
        upper = (upper * xu * xu + scale**2 - 1) // scale**2
    su += ceil(F(2 * upper, 35) / (1 - F(1, 9)))
    return F(sl, scale), F(su, scale)


def log_hi(value):
    return log_bounds(F(value))[1]


def sqrt_grid(x, scale=10**6):
    x = F(x)
    a = isqrt(x.numerator * scale**2 // x.denominator)
    return F(a, scale), F(a + 1, scale)


def is_prime_power(d):
    if d == 1:
        return True
    p = next((a for a in range(2, isqrt(d) + 1) if d % a == 0), d)
    while d % p == 0:
        d //= p
    return d == 1


LINK = F("5.1441")
KNIT = F("4.0701")
RET = F(49979, 50000)
HISTORY = F("13.085")
TINY = F(".001")
SMALL = dict(zip("CLP", map(F, ("9.032603", "9.032694", "22.713533"))))


def up(value, scale):
    return F(ceil(value * scale), scale)


def root(x):
    return sqrt_grid(x, 10**9)[1]


def loglo(x):
    return log_bounds(x)[0]


E = F(1, 10**7)
DELTA = F(1, 10**5)
RATE = (1 + DELTA) / (1 - DELTA)

CLEAN = F(1, 10**6)
TAIL = F(21, 100)
CLEANUP_SCALE = 10**12
SCALE = 10**11


def bonf(q, x, share=False):
    """Outward lower bounds for survival, or its binomial ownership integral."""
    m = q - 1 if share else q
    return sum(
        (-1) ** i * comb(m, i) * x**i / (i + 1 if share else 1) for i in range(min(7, m) + 1)
    )


@lru_cache(None)
def stage(shape, rho, exact_tail=False):
    v, q, load, h = design(shape)
    beta = q * rho
    if exact_tail:
        # Uniform lower bounds in q, including q beyond machine range.
        left, cut, share = 1 - beta, 1 - 2 * beta, 1 - beta / 2
        g = 2 * KNIT
    else:
        left, cut, share = bonf(q, rho), bonf(q, 2 * rho), bonf(q, rho, True)
        g = 2 * min(LINK * F(h - 1, h), KNIT)
    # The tested proportions have E slack. k and delta are before ceiling.
    k = 1 / (cut - 2 * E)
    dense = (g + 2 * E) / (left - 2 * E)
    sep = k * beta + 3 * E
    W = max(dense * beta + 4 * E, (2 + 8 * E) / (share - 3 * E))
    R = max(F(49, 16) * sep, 2 * sep + W + 3 * E) + E
    return up(R * load, SCALE), (left, cut, share, k, dense, sep, W, R)


def designs_to(limit):
    return [i for i in range(1, limit + 1) if is_prime_power(i)] + [(v,) for v in range(4, 10)]


def prepare():
    """A rational geometric grid. Only nearby designs need be tried for an upper certificate."""
    ids = designs_to(4096)
    ordered = sorted(((design(d)[1], i, d) for i, d in enumerate(ids)))
    sizes = [s[0] for s in ordered]
    records = [(F(1), F(2), None)]
    x = F(1, 12)
    ratio = F(63, 64)
    while x > TAIL / plane(4096):
        # Trim dyadic/rational growth by rounding DOWN the NEXT target.
        best = None
        lo = bisect_left(sizes, F(12, 100) / x)
        hi = bisect_right(sizes, F(33, 100) / x)
        for q, _, d in sorted(ordered[lo:hi], key=lambda t: t[1]):
            r, _ = stage(d, x)
            if best is None or r < best[0]:
                best = r, d
        if best is not None and best[0] < records[-1][1]:
            records.append((x, *best))
        x = F(x * ratio * 10**15 // 1, 10**15)
    return records


def with_tail(records, d):
    x = TAIL / plane(d)
    # The envelope is attached at d *before* the subsequent geometric tail.
    r, params = stage(d, x, True)
    chosen = [s for s in records if s[0] > x and s[1] > r]
    chosen.append((x, r, ("tail", d)))
    return chosen, params[-1]


def pool_blocks(ranks, gaps):
    """Pool consecutive gaps whose ideal speeds would decrease."""
    blocks = []
    for i, (a, r) in enumerate(zip(gaps, ranks)):
        following = ranks[i + 1] if i + 1 < len(ranks) else 0
        blocks.append([a, r - following, 1])
        while len(blocks) > 1:
            a0, d0, _ = blocks[-2]
            a1, d1, _ = blocks[-1]
            if a0 * d1 <= a1 * d0:
                break
            a1, d1, c1 = blocks.pop()
            blocks[-1][0] += a1
            blocks[-1][1] += d1
            blocks[-1][2] += c1
    return blocks


def speed_list(blocks):
    return [root(a / d) for a, d, count in blocks for _ in range(count)]


def certify_step(d, x, r0, r1, prev, tail=False):
    v, q, load, h = design(d)
    actual, (left, cut, share, k, dense, b, W, R) = stage(d, x, tail)
    check(
        actual == r1 and 2 * b + W > F(49, 16) * b and R > 2 * b + W + E, "fractional extraction"
    )
    check(
        k * (cut - E) > 1 + E and k * (left - E) > 1 and left - E - 1 / k > F(".035"),
        "cut and small dominators",
    )
    check(dense * (left - E) > 2 * min(LINK * F(h - 1, h), KNIT) + E, "linked witness")
    check(
        W > dense * q * x + 2 * E and W * (share - 2 * E) > 2 + 5 * E, "ownership and dense leaf"
    )
    check(q * load == h and load > r0 / 32 and h < 50 / r0 and r0 > r1, "stage geometry")
    check((1 - E / 20) * (W - 2 - 2 * E) - W * (1 - share) > E / 2, "ownership exponential margin")
    check(prev / x > F("1.001") and 0 < x < 1 and q * x < F(".34"), "positive quotas")


def schedule(records, d, online):
    rows, c = with_tail(records, d)
    gaps = [log_hi(a[0] / b[0]) for a, b in zip(rows, rows[1:])]
    ranks = [a[1] for a in rows[:-1]]
    # At the left endpoint of each block of equal speeds only its LAST target is needed.
    # Keeping intermediate records and hazards is also legal.
    if online:
        # Treat the last positive drop separately; coordinate of the first tail label is below.
        drops = [rows[i][1] - rows[i + 1][1] for i in range(len(gaps))]
        blocks = []
        for a, z in zip(gaps, drops):
            blocks.append([a, z, 1])
            while (
                len(blocks) > 1 and blocks[-2][0] * blocks[-1][1] > blocks[-1][0] * blocks[-2][1]
            ):
                a1, z1, k1 = blocks.pop()
                blocks[-1][0] += a1
                blocks[-1][1] += z1
                blocks[-1][2] += k1
        transition = root(2 * d * log_hi(4) / c)
        speeds = [min(g, transition) for g in speed_list(blocks)]
        mass = dur = F(0)
        previous = F(0)
        for r, a, g in zip(ranks, gaps, speeds):
            mass += r * (g - previous)
            dur += a / g
            previous = g
        # Subsequent orders double. An outward bound C/d on the last rank,
        # then speeds grow by sqrt(2) <= t, using rational geometric ratio t.
        t = F(1414214, 1000000)
        first = transition
        mass += rows[-1][1] * (first - previous)
        mass += c / d * first * (t - 1) / (2 - t)
        dur += log_hi(4) / first * t / (t - 1)
        value = RATE * mass * dur / (1 - CLEAN) + F(2, CLEANUP_SCALE) / CLEAN + E
    else:
        value = (
            RATE * (sum(r * a for r, a in zip(ranks, gaps)) + 2 * c * log_hi(4) / d)
            + F(2, CLEANUP_SCALE)
            + min(E, F(1, 10**7))
        )
    for a, b in zip(rows, rows[1:]):
        last = b[2] == ("tail", d)
        certify_step(d if last else b[2], b[0], a[1], b[1], a[0], last)
    record = RESULTS.setdefault("thinning", {}).setdefault(str(U0), {})
    if "steps" not in record:
        record["steps"] = [
            {
                "target": str(x),
                "rank_upper": str(r),
                "design": (
                    name_text(d)
                    if not isinstance(d, tuple) or isinstance(d[0], str)
                    else "pairs(" + str(d[0]) + ")"
                ),
            }
            for x, r, d in rows[1:]
        ]
        record["tail_rank_multiplier"] = str(c)
    if online:
        record["online"] = {
            "mass_upper": str(mass),
            "duration_upper": str(dur),
            "speeds": [str(x) for x in speeds],
            "transition": str(first),
        }
    return value, len(rows) - 1


def cap_profiles(records):
    # Greedy handoff targets need not themselves certify a new rank.
    targets = [F(1)]
    for _ in range(200):
        targets.append(targets[-1] * F(19, 20))
    result = []
    for x in targets[1:]:
        prefix = [r for r in records if r[0] > x]
        ranks = [r[1] for r in prefix]
        prob = [r[0] for r in prefix] + [x]
        A = [log_hi(z / y) for z, y in zip(prob, prob[1:])]
        off = RATE * sum(r * a for r, a in zip(ranks, A))
        blocks = pool_blocks(ranks, A)
        # With directed rational speeds, use actual mass * actual duration.
        mass = duration = F(0)
        for a, d, count in blocks:
            g = root(a / d)
            mass += d * g
            duration += a / g
        early = RATE * mass * duration
        result.append((x, up(off, SCALE), up(early, SCALE)))
    return result


def q0(mode, y, p):
    y, p = F(y), F(p)
    if not y:
        return F(0)
    c = min(y, (y + 3 * p) / 4)
    v = min(y, (y + p) / 2, max(y / 2, y / 3 + p))
    if y > 2 * p:
        v = min(v, 2 * p * (1 + log_hi(y / (2 * p))))
    if mode == "C":
        v = min(v, c)
    if mode == "L":
        v = min(v, max(c, (y + c) / 3))
    if mode == "P":
        for m in range(3, 33):
            threshold = F(m * m - 3 * m + 4, m * m - m + 2)
            v = min(v, max(c + (y - c) / m, threshold * y))
    return v


@lru_cache(None)
def qprice(mode, y, p):
    y, p = F(y), F(p)
    v = q0(mode, y, p)
    if mode == "C" and y > 6 * p:
        # At relative order >2(j-2), independence number is at least j (j>=5).
        stop = min(y, 90 * p)
        strip = F(9, 4) * p
        for j in range(5, 48):
            span = max(F(0), min(2 * p, stop - 2 * (j - 2) * p))
            strip += span / j
        if y <= 90 * p:
            v = min(v, strip)
        if y > 8 * p:
            v = min(v, (F(11, 4) + 2 * log_hi(y / (8 * p))) * p)
    if mode == "L" and y > F(24, 5) * p:
        # A bounded two-bin list thinning; normalized arithmetic allowances
        # for sampling and rounding are paid here, before the generic deletion pad.
        cost = 2 * RATE * log_hi(y / (F(24, 5) * p)) + F(9, 4)
        v = min(v, ((1 + DELTA) * cost + F("0.0001")) * p)
    return v


def simple_cap(mode, D, small, profiles):
    D = F(D)
    best = min(D + E, small[mode] + E)
    for x, off, early in profiles:
        late = D * x + E
        if mode == "C":
            price = off + late + E
        elif mode == "L":
            price = (1 + DELTA) * (off + late) + E
        else:
            price = (1 + DELTA) * (root(early) + root(late)) ** 2 + E
        best = min(best, price)
    return up(best, 10**7)


PROFILES = ()


@lru_cache(None)
def cap(mode, d):
    return simple_cap(mode, d, SMALL, PROFILES)


@lru_cache(None)
def footprint(mode, k, p, h=0):
    d = (2 * router_density(k) + k + F(".03") + h) / p
    return (max(F("5.28"), cap(mode, d)) + F(".002")) * p


def hist(mode):
    return (
        max(F("7.052"), SMALL[mode]) + F("3.017")
        if mode == "C"
        else max(HISTORY, SMALL[mode] + F(".001"))
    )


@lru_cache(None)
def stars(k, p, T, family, size=0, count=96, record=False):
    k, p, T = map(F, (k, p, T))
    B = T - F(".004")
    if B <= 3 * k:
        return None
    worst = F(0)
    intervals = []
    for i in range(count):
        l, h = 2 * k * i / count, 2 * k * (i + 1) / count
        if family == "history":
            L = hist("C") * p
        elif family == "overlap":
            L = min(size * p + h, (size * p + h + 3 * p) / 4) + F(".001") * p
        else:
            L = footprint("C", k, p, h)
        a = F(".99") - k / (B - h)
        D = B - max(h, L) - F(".001")
        if min(a, D) <= 0:
            return None
        C = k * (2 * k - l) / a
        disc = D * D - 4 * C
        if disc <= 0:
            return None
        w = 2 * C / (D + sqrt_grid(disc, 10**8)[0]) + F(".001")
        if w * (D - w) <= C or B - h - w <= L + F(".001"):
            return None
        if record:
            intervals.append(
                {
                    "left": str(l),
                    "right": str(h),
                    "quotient_price": str(L),
                    "repair_upper": str(w),
                    "product_surplus": str(w * (D - w) - C),
                }
            )
        worst = max(worst, L + w + F(".002"))
    return intervals if record else worst


def router_density(k):
    return min(LINK * (k - 1), KNIT * k)


def router_pass(mode, k, p, T, bare):
    intake = 2 * router_density(k) / RET + PAD
    return bare > intake or (
        T > intake + F(".04")
        and T > 3 * k + p * cap("L" if mode == "C" else mode, (intake + F(".01")) / p) + PAD
    )


def two_zone(k, p, T, x):
    """All eligible offers in the inner set, shared heads in its collar."""
    old = F("1.02") * p
    if T <= 6 * k + PAD or T - F("2.5") * k - PAD <= (x + TINY) * p:
        return None
    return F("1.023") * p + (x + F(".002")) * p * T / (T - old - PAD)


def joint_cost(k, p, T, e, x, bounded_price):
    candidates = [(e + x * p, "separate")]
    if T > 6 * k + PAD and T - F("2.5") * k - PAD > (bounded_price + TINY) * p:
        candidates.append(
            (
                F("1.032") * p + (bounded_price + F(".002")) * p * T / (T - F("2.5") * k - PAD),
                "prefix",
            )
        )
    price = two_zone(k, p, T, bounded_price)
    if price is not None:
        candidates.append((price, "collar"))
    return min(candidates)


@lru_cache(None)
def adaptive_prefix(mode, k, p, T):
    # A lower quarter-grid sigma pays only for ratios actually used.
    if T <= 6 * k + PAD:
        return None
    sigma = F(((T - PAD) / k * 4).__floor__() - 8, 4)
    if sigma < 4:
        return None
    return reserved_cost(mode, k, p, sigma)


def extract_new(mode, k, p, T):
    e = extraction(mode, k, p, T)
    if e is None or mode == "C":
        return e
    # Empty footprint, no peeling, only the two boundary layers.
    price = two_zone(k, p, T, SMALL[mode] + TINY)
    return min(x for x in (e, price, adaptive_prefix(mode, k, p, T)) if x is not None)


def cover(name):
    """Mean occurrences, vector of distinct positive loads, number of pieces."""
    if isinstance(name, int):
        q = plane(name)
        return F(name + 1), (F(name + 1, q),), q
    if name[0] == "pairs":
        v = name[1]
        return F(v - 1), (F(2, v),), comb(v, 2)
    if name[0] == "triangle":
        weights = name[1:]
        return F(2), tuple(sorted(set(1 - w for w in weights))), 3
    # Replace one point of the order-d plane by a triangle on its line labels.
    d, x = name[1:]
    return d + 1 + x, (2 * x / 3, x / (d + 1) + (1 - x) / d), plane(d) + 2


@lru_cache(None)
def resources(mode, name, rooted, p, N):
    h, loads, q = cover(name)
    k = h + int(rooted)
    if k > 12:
        return None
    history = hist(mode)
    if mode == "C":
        if rooted:
            e0 = ordinary_leaf_cost(k, p, N)
            if e0 is None:
                return None
            sh = stars(k, p, N, "history")
            hcost, how = min(
                [(e0 + history * p, "separate")] + ([(sh, "stars")] if sh is not None else [])
            )
        else:
            if not (
                F(10, 113) * N > k + PAD
                or (N - k > SMALL["C"] * p + PAD and N > 2 * LINK * k + F("1.02") * p + PAD)
            ):
                return None
            e0, hcost, how = F(0), history * p, "bare"
    else:
        e0 = extract_new(mode, k, p, N)
        if e0 is None:
            return None
        hcost, how = joint_cost(k, p, N, e0, history, history)
    if not router_pass(mode, k, p, N, N - e0):
        return None
    if mode == "C" and not rooted and N <= 2 * router_density(k) / RET + PAD:
        return None
    M = N - hcost
    probe = ordinary_leaf_cost(2 * p, p, M) if mode == "C" else extract_new(mode, 2 * p, p, M)
    district = F("14.1") if U0 == 735 else F("17.06")
    if probe is None or M - probe <= district * p + PAD:
        return None
    b = F(q - 1, q) + (F(".0001") if U0 == 735 else F(0))
    V = M - probe - (b + TINY) * p
    transfer = False
    if k >= 2 * p and M > b * p + 8 * p + PAD:
        V = M - b * p - F(".005")
        transfer = True
    if mode != "C":
        e = extract_new(mode, k, p, V)
        if e is None or not router_pass(mode, k, p, V, V - e):
            return None
        path = footprint(mode, k, p) / p
        debit, method = joint_cost(k, p, V, e, path, max(F("5.282"), SMALL[mode] + TINY))
    else:
        e = ordinary_leaf_cost(k, p, V)
        if e is None or not router_pass(mode, k, p, V, V - e):
            return None
        sh = stars(k, p, V, "piece")
        debit, method = min(
            [(e + footprint(mode, k, p), "separate")] + ([(sh, "stars")] if sh is not None else [])
        )
    return (N, e0, hcost, M, M - V, V, debit, V - debit, how, method, transfer)


def flush_prices():
    for func in (resources, stars, footprint, cap):
        func.cache_clear()


def minimum_row(mode, name, rooted, p, required=None, lower=0, upper=170000):
    _, loads, _ = cover(name)

    def good(a):
        N = F(a, 1000)
        row = resources(mode, name, rooted, p, N)
        demand = N * max(loads) if required is None else required
        return row is not None and row[7] > demand + PAD

    if not good(upper):
        return None
    while upper - lower > 1:
        mid = (upper + lower) // 2
        if good(mid):
            upper = mid
        else:
            lower = mid
    return F(upper, 1000)


PGRID = tuple(F(i, 8) for i in range(8, 17))


def parameter_table(mode, menu):
    """Backward dynamic program on upper rank endpoints. Child roundings use dummy roots."""
    table = {}
    for p in reversed(PGRID):
        choices = []
        for name in menu:
            _, loads, _ = cover(name)
            if p == 2:
                N = minimum_row(mode, name, True, p)
            else:
                demand = max(
                    l * table[next(s for s in PGRID if s >= min(F(2), p / l))][0] for l in loads
                )
                N = minimum_row(mode, name, True, p, demand)
            if N is not None:
                choices.append((N, name))
        table[p] = min(choices, key=lambda z: z[0])
        N, name = table[p]
        row = resources(mode, name, True, p, N)
        needs = [
            l * table[next(s for s in PGRID if s >= min(F(2), p / l))][0] for l in cover(name)[1]
        ]
        check(row[7] > max(needs) + PAD, "all inherited-rank children of selected row")
    choices = []
    for name in menu:
        needs = [
            l * table[next(s for s in PGRID if s >= min(F(2), 1 / l))][0] for l in cover(name)[1]
        ]
        N = minimum_row(mode, name, False, F(1), max(needs))
        if N is not None:
            choices.append((N, name))
    best = min(choices, key=lambda z: z[0])
    return table, best


def name_text(name):
    if isinstance(name, int):
        return str(name)
    return str(name[0]) + "(" + ",".join(map(str, name[1:])) + ")"


def geometry_checks():
    tau, c = F(1, 420000), 10**107
    # The width of the large graph split is at most three quarters plus tau.
    ratio = F(".9823")
    check(F(3, 4) + tau < ratio**16 and F(".8") < F(".9") ** 2, "split-size ratios")
    check(10 / exp_lower(F(U0, 2)) + 3 * tau / (1 - ratio) < 1 - RET, "retention at 735")
    check(2 * (6553600 * 30) ** 2 < c * tau**16, "large minor density")
    check(c * tau / 120 > 4 and c * tau**12 > 10**18, "sample and branch floors")
    # x <= P^3/(c u^3).  eta^5 d >= tau^5 P^(1/16)(c u^3)^(5/16).
    # Divide by u^2.  The ratio increases for u>=735.
    check(
        tau**80 * exp_lower(U0) * (c * U0**3) ** 5 > (65536 * 60 * U0**2) ** 16,
        "mu>60u, improved splitting exponent",
    )
    check(
        F(U0, 16) > 2 and 20 * U0 > (4 + F(3, 8)) * U0 + log_upper(1000 / tau**2),
        "count-tail exponent and monotonicity",
    )
    # Collar of S + a ban prefix; this is additive to the localized footprint.
    f01 = lambda u: 6400**2 * 10000 * u + 200
    B = 36 * (1 + f01(U0)) + 200 * 12**2
    E = (1 + f01(U0)) * (36 + B) + 200 * 12**2
    check(E < 10**28 * U0**2, "two bounded boundary layers")
    one_core = c * U0**3 + 12 * (3 * 10**16 * U0 + 4) + E
    frac = F(6, 25)
    f24 = 6400**2 * U0 / frac**2 + 2 / frac
    check(
        (1 + f24) * one_core < exp_lower(F(2, 5) * U0), "piece with the larger junction and collar"
    )
    hist_x = 91 * (
        10**8 * U0 * 10**91 * U0**3 + 8 * 10**8 * U0 + 7 + (3 * 10**8 * U0 + 1) * 3 * 10**16 * U0
    )
    check(
        (11 * 10**10 * U0) * (hist_x + E) < exp_lower(F(2, 5) * U0),
        "history with the second collar",
    )
    check(
        F(2, 5) * U0 > 5 and F("5.28") - F("4.02") > 1 + frac + F(".01"),
        "monotone envelopes and piece peeling",
    )
    g = LINK
    top = 2 + 2 / (g - 5)
    check(top < 16 and g * g - 4 * g > (6 - g) ** 2, "mass-test cutoff and large linked core")
    for y in (F(10), top):
        check(
            g * (y - 2) - (y * y / 4 + F(25, 3) + (y - 10) / 1000) > F(".015"),
            "concave no-linkage peeling margin",
        )
    check(
        F(10 * 10**9 - 1, 16 * 10**9 - 1) / 1000 - F(1, 2 * 10**9) >= F(1, 2000),
        "sample excess at the larger endpoint",
    )
    check(F(7, 6) + F(6, 4) < 3 and exp_lower(50) > 16 * 10**9, "integer peeling errors")
    check((KNIT - 4) * (2 * KNIT - 1) > F(1, 2) + F(".0005"), "massed terminal-edge debit")
    check(
        exp_lower(U0) > 10**12 and 128 * 1000 < exp_lower(U0) / 10**6,
        "bounded terminal arity and integer offsets",
    )
    for k in range(2, 13):
        check(2 * router_density(F(k)) + k >= 6 * k, "piece degeneracy order")
    check(
        F("13.08") - 2 * F("6.03") >= F("1.02") and F("7.05") - 2 * F("3.015") >= F("1.02"),
        "two history peelings",
    )
    check(
        3 * F("1.005") == F("3.015") and F(".002") * exp_lower(U0) > 100,
        "own-path and integer margins",
    )
    check(20 * 10**7 / exp_lower(U0) < TINY, "finite design rounding and template padding")
    check(F("1.023") - F("1.02") > F(10, 10**7), "collar tails and ceiling allowance")


def localisation(u, tau, c, retention):
    """Uniform in log P >= u. Polynomial/exponential ratios increase there."""
    ratio = F(".9823") if u == 735 else F(".9824")
    check(F(3, 4) + tau < ratio**16 and F(".8") < F(".9") ** 2, "shrinking order")
    check(10 / exp_lower(F(u, 2)) + 3 * tau / (1 - ratio) < 1 - retention, "relative density loss")
    check(c * tau / 120 > 4 and c * tau**12 > 10**18, "seed and quotient floors")
    check(c * tau**16 > 2 * (6553600 * 30) ** 2, "contracted density")
    check(
        tau**80 * exp_lower(u) * (c * u**3) ** 5 > (65536 * 60 * u * u) ** 16,
        "all-neighbour count",
    )
    check(
        20 * u > (4 + F(3, 8)) * u + log_hi(1000 / tau**2) and u > 17,
        "count failure and monotonicity",
    )
    RESULTS.setdefault("localisation", {}).setdefault(str(u), {})[str(tau)] = {
        "order_multiplier": str(c),
        "retention": str(retention),
        "loss_upper": decimal_text(10 / exp_lower(F(u, 2)) + 3 * tau / (1 - ratio), 9),
    }


def knitting():
    # Write m=2g+s, with 0 <= g <= m/2 and a>=2. Each margin is affine.
    for a in (2, 3):
        for m, g in ((0, 0), (1, 0), (2, 1)):
            D = 4 * m + 8 * a
            j = m - g
            d = D - a - m - g
            check(D - 2 * a - F(3, 2) * m - 2 * m == F(m, 2) + 6 * a, "cut margin")
            check(
                d - 3 * j == 7 * a + 2 * g and 3 * d - (2 * D - m) == 2 * m - 3 * g + 5 * a,
                "remaining degree and diameter",
            )
            check(D - 3 * a - 7 - 2 * m - 2 * g - 2 * j == 5 * a - 7 >= 3, "nearly full forest")
            check(
                D - 2 * a - F(3, 2) * m - 2 * g - 2 * j == F(m, 2) + 6 * a,
                "disconnected remainder",
            )
    # The edge loss is integral. Subtract the contracted edge and at most a-1 root edges.
    for a in (2, 10**3):
        D = 4 * 10**9 + 8 * a
        check(D + 1 - 1 - (a - 1) == D - a + 1, "contraction codegree including integral excess")
    check(
        KNIT - 4 > F(8, 10**6)
        and (KNIT - 4 - F(8, 10**6)) * (2 * KNIT - 1 - F(2, 10**9)) > F(1, 2),
        "all bounded arities including finite and infinite plane tails",
    )
    check(exp_lower(606) > 10**9 and 10**9 * (KNIT - 4 - F(8, 10**6)) > 2, "shifted-core floors")
    j = 10**9
    y = 2 + 2 / (LINK - 5)
    check(10 < y < 16 and (LINK - 5) * (y - 2) == 2, "massed pair endpoints")
    for x in (F(10), y):
        check(
            LINK * (x - 2) - (x * x / 4 + F(25, 3) + (x - 10) / 1000) > F(".015") > F(3, j),
            "concave pair-linkage polynomial",
        )
    check(
        2 * F(1, 2000) ** 2 / 10 >= F(1, 20000000) and exp_lower(50) > 16 * j,
        "without-replacement lower tail",
    )
    check(
        F(9, 2) + (F(16 - 9, 6) + F(5, 3)) + (F(64 - 16, 4) + 4) + 10 == F(100, 3)
        and F(7, 6) + (y - 10) / 4 < 3,
        "affine peeling sum and integer error",
    )
    # The affine forest comparisons were evaluated on a basis. These slopes extend them
    # to m=2g+s, s>=0, and all integer a>=2.
    check(
        2 * F(1, 2) == 1 and 2 * 2 - 3 == 1 and 5 * 2 - 7 == 3,
        "nonnegative slopes and the minimum arity",
    )
    # In a subfamily of i carriers, i*b0 pays (i-1)(P-1) duplicate memberships.
    # Test all ceiling residues; increasing P by q adds q-1 to b0.
    for q in (7, 9, 13, 15, 21, 31):
        for p in range(2, q + 2):
            loss = ceil(F((q - 1) * (p - 1), q))
            check(
                loss < p
                and loss <= F(q - 1, q) * p + 1
                and all(i * loss >= (i - 1) * (p - 1) for i in range(1, q + 1)),
                "integral Hall demands for every residue",
            )
    delta = F(1, 4)
    filler = 800
    size = ceil(4 * (filler + 4) / delta)
    lg = 4 * size**2 + 1000
    check(
        2**40 > (filler + 6) * 1024 / delta**2
        and lg - size**2 > 60 + lg.bit_length()
        and F(filler, 8) > 3 * 6 + 7,
        "rooting example: assignment entropy and common neighbours",
    )
    RESULTS["junctions"] = {
        "pair_density": str(LINK),
        "knitting_density": str(KNIT),
        "maximum_arity_ratio": "1/1000000",
        "minimum_terminals": 10**9,
        "knitting_product_lower": exact((KNIT - 4 - F(8, 10**6)) * (2 * KNIT - 1 - F(2, 10**9))),
        "pair_polynomial_endpoint_margins": [
            exact(LINK * (x - 2) - (x * x / 4 + F(25, 3) + (x - 10) / 1000)) for x in (F(10), y)
        ],
    }


def stage_geometry(rows):
    u = U0
    # T/entropy >= exp(u/5)/(1000*128*scale^2*u^4/(eps*delta^2)).
    scale = CLEANUP_SCALE
    surplus = E * DELTA**2 / 128
    check(surplus > 0 and E / 20 > DELTA**2 / 2, "common exponential tilt")
    check(F(3, 5) * u > 5 and F(1, 5) * u > 4, "uniform monotone probability envelopes")
    exponent = surplus * exp_lower(F(3, 5) * u) / (scale * u) ** 2
    cut_entropy = 1000 * exp_upper(F(2, 5) * u) * u * u
    copy_entropy = 3 * u * (50 * scale * u) ** 2 * 2
    check(exponent > 2 * (cut_entropy + copy_entropy + 10 * u), "simultaneous experiments")
    if u == 606:
        check(exponent > 3 * 10**15 * cut_entropy, "auxiliary cut concentration ratio")
    rset, c = with_tail(rows, 4096)
    check(
        c > 2 and c < 3 and rset[-1][1] < c / 4096 and rset[-1][1] > F(1, scale * u), "tail entry"
    )
    check(
        2 * 4096 + 1 < 32 * 4096 / c and c * (2 * 4096 + 1) / 4096 < 50, "geometric tail geometry"
    )
    check((rset[-1][1] * 10**11).denominator == 1, "finite attachment grid")
    check(len(rows) + 62 + log_hi(u) / loglo(2) < 3 * u, "number of rank tests")
    eventually(1, u, 10**38, 2)
    eventually(F(1, 10), u, 10**8, 0)
    check(
        2 * (50 * scale * u + 2) ** 2 < E * exp_lower(u)
        and 3 * u + 2 < min(E, F(1, 10**7)) * exp_lower(u),
        "load rounding and total quota ceilings",
    )
    check(F(3) * u > log_hi(16 * 3 * u) + F(14, 5) * u, "leaf probability")
    check(DELTA**2 * F(9, 10000) * exp_lower(u) / (3 * scale * u) > 5 * u, "bin shortfalls")
    check(100 * F(".035") > 2 and 4 * (101 * 2 + 3) * 2 < 2000, "cut domination")
    prevlist = [r[0] for r in rows]
    for j in range(1, 201):
        x = F(19, 20) ** j
        prev = min(r for r in prevlist if r > x)
        check(loglo(prev / x) > F(1, 10**7) and x > F(1, 30000), "handoff gap")
    check(
        2 * F(1, 30000) / F(".34") > F(1, 10**4) and DELTA**2 * exp_lower(u) / 10**11 > 30 * u,
        "bounded-prefix bin quotas",
    )


def continuum(c):
    l, r = F(1, 4), F(1)
    check(log_hi(c / l) + 1 < 2 / l and loglo(c / r) + 1 > 2 / r, "continuum head bracket")
    for _ in range(42):
        m = (l + r) / 2
        low, high = log_bounds(c / m)
        if high + 1 < 2 / m:
            l = m
        elif low + 1 > 2 / m:
            r = m
        else:
            break
    return (2 + l) * (2 * loglo(c / r) + 4), (2 + r) * (2 * log_hi(c / l) + 4)


def barriers():
    target = F("6.20")

    def taylor(x):
        x = F(x)
        term = value = F(1)
        for i in range(1, 9):
            term *= x / i
            value += term
        return value

    check(
        4 > target**2 * F(".09")
        and F(1, 2) * (2 * taylor(1) + LINK * taylor(F(1, 2))) ** 2 > target**2,
        "balanced covers outside the finite beta interval",
    )
    # At h>=5 the density is always KNIT and h/sqrt(q) pays the finite-q share correction.
    shapes = [
        (F(h * h, h * h - h + 1), min(LINK * F(h - 1, h), KNIT), F(h * h - h, h * h - h + 1))
        for h in (2, 3, 4)
    ] + [(F(1), KNIT, F(1))]

    def interval(a, b):
        for factor, g, s in shapes:
            share = 1 - s * a / 2 + b * b / 6
            R = 2 * a * taylor(2 * a) + max(2 * g * a * taylor(a), 2 / share)
            if R * R * factor <= target**2 * b:
                return False
        return True

    def verify(a, b):
        if interval(a, b):
            return 1
        check(b - a > F(1, 10**6), "cover floor interval resolves")
        m = (a + b) / 2
        return verify(a, m) + verify(m, b)

    cells = sum(verify(F(i, 100), F(i + 1, 100)) for i in range(9, 50))
    check(F(4, 5) * LINK > KNIT and (F(1) + F(1, 2)) ** 2 < 5, "large-arity share correction")
    q = plane(512)
    x = F(2197, 10000 * q)
    r = stage(512, x)[0]
    check(
        r * r < F("6.213720") ** 2 * x < F("6.215") ** 2 * x,
        "finite upper comparison for the rank constant",
    )
    continuum_rows = {}
    for c in (target, F("6.215"), F("6.25")):
        lo, hi = continuum(c)
        continuum_rows[str(c)] = {
            "lower": decimal_text(lo, 8, False),
            "upper": decimal_text(hi, 8),
        }
    check(F("22.54") < continuum(target)[0], "fixed nested-rate floor")
    split = F(20, 11)
    check(1 - 1 / split >= F(9, 20) and (5 - 2 * split) / 3 >= F(9, 20), "complete join")
    p = 2**20000
    check(
        (p // 2) * (p // 2 - 1) // 2 - 4 * p > p * p // 10
        and F(p, 10 * 2 ** (128**2)) > 64 * 20001 + 1,
        "two-shore minor union bound",
    )
    check(
        F(15, 2) * F(7, 15) ** 2 / 2 > F(1, 2) and p // 2 > 2 * (5 + 20000) + 2 and 64**5 < p * p,
        "two-shore degree and order",
    )
    check((1 - F(1, 4)) ** 2 < 1 - F(1, 4) and F(3, 4) > 0, "cross-edge survival")
    RESULTS["barriers"] = {
        "lower_rank_coefficient": str(target),
        "intervals": cells,
        "continuum": continuum_rows,
        "plane_512_rank": str(r),
        "plane_512_target": str(x),
        "join_slack": "9/20",
        "two_shore_order": "2^20000",
    }


def finite():
    small_density_bounds()
    expected = {
        400: ("38.79", ".000295"),
        500: ("41.39", ".000279"),
        620: ("44.21", ".000264"),
        650: ("44.99", ".000172"),
        760: ("47.39", ".000200"),
    }
    profiles = finite_multilevel()
    check({p[0] for p in profiles} == set(expected), "five bridge windows")
    for u, coef, surplus in profiles:
        want, lower = expected[u]
        check(coef == F(want) and surplus > F(lower), "certified finite coefficient")
        RESULTS["finite_bridge"][str(u)]["printed_surplus_lower"] = lower


def verify_rows():
    menu = {
        "C": (3, ("refine", 2, F(3, 5))),
        "L": (3, 4, ("refine", 3, F(7, 20)), ("refine", 2, F(3, 5))),
        "P": (4, 5),
    }
    expected = {"C": ("68.007", "43.911"), "L": ("74.527", "48.618"), "P": ("115.151", "73.952")}
    data = RESULTS["assembly"] = {}
    for mode in "CLP":
        table, (B, outer) = parameter_table(mode, menu[mode])
        R, parent = table[F(2)]
        check((R, B) == tuple(map(F, expected[mode])), "headline resource pair")
        check(mode != "L" or parent == ("refine", 3, F(7, 20)), "unequal-load list row")
        rank = data[mode] = {
            "rooted_grid": {
                str(p): [str(n), name_text(design)] for p, (n, design) in table.items()
            }
        }
        for case, n, name, p, rooted in (
            ("rooted", R, parent, F(2), True),
            ("outer", B, outer, F(1), False),
            ("strict_outer", B - F(".000004"), outer, F(1), False),
        ):
            row = resources(mode, name, rooted, p, n)
            loads = cover(name)[1]
            demand = (
                max(l * table[next(s for s in PGRID if s >= min(F(2), p / l))][0] for l in loads)
                + PAD
            )
            check(row is not None and row[7] > demand, "strict recursive child inequality")
            if mode == "C":
                k = cover(name)[0] + int(rooted)
                witnesses = {"piece": stars(k, p, row[5], "piece", record=True)}
                if rooted:
                    witnesses["history"] = stars(k, p, n, "history", record=True)
                check(
                    all(x and len(x) == 96 for x in witnesses.values()),
                    "all boundary reserve intervals",
                )
                rank.setdefault("star_intervals", {})[case] = witnesses
            rank[case] = {
                "design": name_text(name),
                "resources": list(map(str, row[:8])),
                "routes": list(row[8:]),
                "demand": str(demand),
            }
        for s, (_, name) in table.items():
            h, loads, q = cover(name)
            check(q <= 91 and max(loads) < 1 and h + 1 < 12, "padded design fits")
            if isinstance(name, tuple):
                d, x = name[1:]
                check(3 * loads[0] + (q - 3) * loads[1] == h, "unequal load balance")
            for i in range(1, q + 1):
                check(F(i - 1, i) <= F(q - 1, q) < 1, "Hall demand on every subfamily")
    check(1000 * 1170 < exp_lower(606) * F(".001"), "rounded marks and child slack")
    check(
        (1000 + F(1500) / exp_lower(735)) / (exp_lower(20) - 1 / exp_lower(735)) < F(".000003"),
        "main reserve conversion",
    )


def auxiliary():
    global E, DELTA, RATE, CLEANUP_SCALE, U0, RET, PROFILES
    E, DELTA = F(1, 10**4), F(1, 10**3)
    RATE = (1 + DELTA) / (1 - DELTA)
    CLEANUP_SCALE, U0, RET = 10**5, 606, F(".9908")
    stage.cache_clear()
    rows = prepare()
    stage_geometry(rows)
    value, n = schedule(rows, 4096, False)
    check(value < F("9.054464") and n == 992, "auxiliary ordinary small graph")
    SMALL["C"] = F("9.054464")
    SMALL["L"] = (1 + DELTA) * SMALL["C"] + E
    PROFILES = cap_profiles(rows)
    flush_prices()
    tau1, tau2 = F(1, 18750), F(1, 900)
    c1 = 2 * (6553600 * 30) ** 2 * 18750**16 + 10**60
    c2 = 2 * (6553600 * 30) ** 2 * 900**16 + 10**60
    for t, c, r in ((tau1, c1, RET), (tau2, c2, F(".809"))):
        localisation(U0, t, c, r)
    u = U0
    collar = 10**28 * u * u
    hist = 91 * (10**8 * u * c2 * u**3 + 8 * 10**8 * u + 7 + (3 * 10**8 * u + 1) * 3 * 10**16 * u)
    f24 = 1 + F(6400**2 * u, 1) / F(".24") ** 2 + 2 / F(".24")
    check(
        f24 * (c1 * u**3 + 12 * (3 * 10**16 * u + 4) + collar) < exp_lower(F(2, 5) * u),
        "auxiliary piece fit",
    )
    check(11 * 10**10 * u * (hist + collar) < exp_lower(F(2, 5) * u), "auxiliary history fit")
    check(
        F(".809") * F("16.06") / 2 > F("6.49") and 2 * (exp_upper(u) + 1) < exp_lower(620),
        "auxiliary district and seed",
    )
    eventually(1, u, 10**101, 5)
    check(2 * F("44.21") + 36 < 1000, "finite seed and template priorities")
    R, B = F("68.400"), F("44.206")
    details = {}
    for name, p, n, rooted in (("rooted", F(2), R, True), ("outer", F(1), B, False)):
        row = resources("C", 3, rooted, p, n)
        check(row is not None and row[7] > R * F(4, 13) + PAD, "auxiliary ordinary row")
        details[name] = list(map(str, row[:8]))
    conv = (1000 + F(1500) / exp_lower(606)) / (exp_lower(14) - 1 / exp_lower(606))
    check(conv < F(".0009") and B + conv < F("44.210"), "uniform ordinary conversion")
    RESULTS["auxiliary"] = {
        "cutoff": u,
        "ordinary_small_upper": decimal_text(value, 9),
        "junction_multiplier": str(c1),
        "district_multiplier": str(c2),
        "rows": details,
        "reserve_upper": decimal_text(conv, 9),
    }


def main():
    own = Path(__file__).resolve()
    nodes = ast.walk(ast.parse(own.read_text(encoding="utf-8")))
    check(
        not any(isinstance(n, ast.Constant) and type(n.value) in (float, complex) for n in nodes),
        "zero floating-point literals",
    )
    finite()
    structural()
    districts()
    boundary_rows()
    cut_examples()
    knitting()
    geometry_checks()
    localisation(735, F(1, 420000), 10**107, RET)
    localisation(735, F(1, 40000), 10**91, F(".9915"))
    rows = prepare()
    stage_geometry(rows)
    off, n = schedule(rows, 4096, False)
    paint, m = schedule(rows, 4096, True)
    values = (off, (1 + DELTA) * off + E, paint)
    check(
        n == m == 992 and all(val < SMALL[mode] for mode, val in zip("CLP", values)),
        "main small graph",
    )
    RESULTS["small_graph"] = {mode: decimal_text(val, 9) for mode, val in zip("CLP", values)}
    global PROFILES
    PROFILES = cap_profiles(rows)
    RESULTS["handoffs"] = [[str(x), str(off), str(on)] for x, off, on in PROFILES]

    def multipartite_threshold(k):
        return F(k * k - 3 * k + 4, k * k - k + 2)

    check(
        all(multipartite_threshold(k) <= multipartite_threshold(k + 1) for k in range(2, 32)),
        "multipartite monotonicity",
    )
    check(
        F(9, 4) > 2 * RATE and 2 * (1 + DELTA) * RATE > 2 and F(6 + 3, 4) == F(9, 4),
        "strip endpoints and list-bin activation",
    )
    for y in (1, 2, 3, 4, 6, 8, 16, 30, 90):
        RESULTS.setdefault("deletion", {})[str(y)] = {
            m: decimal_text(qprice(m, y, 1), 6) for m in "CLP"
        }
    reference = {
        1: ("1", "1", "1"),
        2: ("1.25", "1.25", "1.375"),
        4: ("1.75", "1.916667", "2.3125"),
        8: ("2.65", "3.271805", "4"),
        30: ("4.844792", "5.915396", "7.416101"),
    }
    for y, endpoints in reference.items():
        for mode, upper in zip("CLP", endpoints):
            check(up(qprice(mode, y, 1), 10**6) == F(upper), "small-set deletion price")
    for d in (16, 24, 35, 50, 68, 100):
        RESULTS.setdefault("degeneracy", {})[str(d)] = {
            m: decimal_text(cap(m, d), 6) for m in "CLP"
        }
    check(2 * RATE * log_hi(F(68, 2)) + 2 + 2 * E < F("9.052863"), "bounded maximum degree")
    check(
        up(cap("P", 68), 10**6) == F("14.725477")
        and up(cap("C", 68), 10**6) == F("8.376334")
        and up(cap("L", 68), 10**6) == F("8.376418"),
        "three bounded-order handoff prices",
    )
    barriers()
    verify_rows()
    auxiliary()
    RESULTS["exact_checks"] = CHECKS
    RESULTS["headlines"] = {
        "ordinary": "44.210",
        "ordinary_above_exp755": "43.911",
        "list": "48.618",
        "paint": "73.952",
    }
    data = (json.dumps(RESULTS, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")
    destination = own.with_name("verification_results.json")
    name = None
    try:
        with NamedTemporaryFile(
            dir=str(destination.parent), prefix=".bounds-", delete=False
        ) as fp:
            name = fp.name
            fp.write(data)
            fp.flush()
            os.fsync(fp.fileno())
        os.chmod(name, 0o644)
        os.replace(name, destination)
    finally:
        if name and os.path.exists(name):
            os.unlink(name)
    print("PASS: {} exact checks; wrote {}".format(CHECKS, destination.name))


if __name__ == "__main__":
    main()
