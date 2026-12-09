#!/usr/bin/env python3
"""Reproduce the numerical certificates for the three colouring bounds.

Run with Python 3.8 or later. Decisions use integers and Fraction values.
Taylor remainders, directed square roots, and monotonicity handle the real
functions. Decimal approximations in the JSON report are for presentation.
The graph constructions and the infinite inductions are proved in the paper.
"""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

RESULTS = {}
MODE = {"C": "ordinary", "L": "list", "P": "paint"}
GRID = 10**35
CHECKS = 0


def integer_text(n):
    """Decimal integer conversion, also for very long rational certificates."""
    try:
        return str(n)
    except ValueError:
        if n < 0:
            return "-" + integer_text(-n)
        scale = 10**1000
        head, tail = divmod(n, scale)
        return integer_text(head) + str(tail).zfill(1000)


def quantity(value):
    """Exact fraction and binary64 approximation, with scale for underflow."""
    q = F(value)
    num, den = integer_text(q.numerator), integer_text(q.denominator)
    result = {"exact": num if den == "1" else num + "/" + den, "approx": float(q)}
    if q and not result["approx"]:
        exponent = len(num.lstrip("-")) - len(den)
        mantissa = q / (F(10) ** exponent)
        if abs(mantissa) < 1:
            mantissa *= 10
            exponent -= 1
        result.update(decimal_mantissa=float(mantissa), decimal_exponent=exponent)
    return result


def grid_input(value):
    """Record a nonnegative intake exactly as printed on the millionth grid."""
    scaled = value * 10**6
    if value < 0 or scaled.denominator != 1:
        raise ValueError("expected an intake on the millionth grid")
    whole, tail = divmod(scaled.numerator, 10**6)
    return {"exact": "{}.{:06d}".format(whole, tail), "approx": float(value)}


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
OFFLINE_DELETION, PAINT_DELETION = F("16.422"), F("30.792")
JUNCTION, DISTRICT = F(20600, 1993), F(25960, 1993)


def density_certificate():
    """Seven block windows through H = exp(760.001)."""
    windows = RESULTS["finite_density_windows"] = []
    degree, cluster, common = map(F, ("24.98", "21.5", "3.1"))
    correction = F("1.00004")
    h_floor = 65536
    check(
        F("2.72") ** 760 * F("1.01") * 20000 < 2**1112,
        "upper range times pair failure scale",
    )
    check(
        exp_upper(F(".001")) < F("1.01")
        and (exp_lower(F(".001")) - 1) * exp_lower(760) > 1,
        "finite upper endpoint includes the next excluded order",
    )
    # e < 2.72, by a geometric majorant for the exponential series tail.
    check(
        sum(F(1, factorial(i)) for i in range(7)) + F(8, 7 * factorial(7)) < F("2.72"),
        "exponential series upper endpoint",
    )
    check(
        38 / (cluster * h_floor) < F(".00004"),
        "depletion at the smallest order",
    )
    check(
        cluster * h_floor / (cluster * h_floor - 38) <= correction,
        "depletion factor after the first block",
    )
    check(
        F(3, 40000) + F(".0009") < F(".001"),
        "total allowance for missing block pairs",
    )
    check(
        F(".0009") * h_floor > F("1.001"),
        "one lost terminal block",
    )
    check(
        F("49.98") * h_floor + 1 < F("49.99") * (h_floor - 1),
        "large-order conversion to the Hadwiger number",
    )

    def row(low, high, b, f, eta, miss, disconnect):
        check(50 < 3 * b, "number of blocks per clique rank")
        check(
            (correction * miss**b / eta) ** b < F(1, 2**1112),
            "raw pair failure across the finite window",
        )
        slack = 1 - b / low - disconnect - eta - F(".001")
        check(slack > 0, "positive finite-window surplus")
        published = {
            21: (".000000013", ".002255"),
            24: (".000000010", ".018231"),
            31: (".000801", ".009449"),
            34: (".061646", ".078085"),
            35: (".191400", ".021730"),
            37: (".207365", ".005688"),
            38: (".210257", ".008232"),
        }
        cap, floor = map(F, published[b])
        check(disconnect <= cap and slack > floor, "finite-window table entries")
        windows.append(
            {
                "lower": quantity(low),
                "upper": quantity(high),
                "block_size": b,
                "minimum_component": f,
                "reserve": quantity(eta),
                "disconnection_bound": quantity(disconnect),
                "surplus": quantity(slack),
                "pair_probability_bound": quantity((correction * miss**b / eta) ** b),
            }
        )

    miss = common / cluster
    row(cluster, cluster, 21, 0, F(".020"), miss, comb(21, 2) * (2 * miss) ** 19)
    rows = [
        ("24.98", "32", 24, 5, ".020"),
        ("32", "41", 31, 8, ".020"),
        ("41", "46", 34, 10, ".030"),
        ("46", "47.5", 35, 11, ".025"),
        ("47.5", "49", 37, 12, ".007"),
        ("49", "49.98", 38, 12, ".005"),
    ]
    check(
        F(rows[0][0]) == degree and F(rows[-1][1]) == 2 * F("24.99"),
        "complete coverage of the larger density interval",
    )
    check(
        all(F(left[1]) == F(right[0]) for left, right in zip(rows, rows[1:])),
        "adjacent windows have a common endpoint",
    )
    for lower, upper, b, f, eta in rows:
        low, high = F(lower), F(upper)
        p = degree / high
        miss = 1 - p
        rho = min(
            (2 * miss) ** (b - 2),
            (1 - (degree - cluster) / high) ** (b - 2) + (1 - common / high) ** (b - 2),
        )
        base = p - F(".00004")
        small = b * sum(
            F(comb(b - 1, i), i + 1) * base**i * (1 - base) ** (b - 1 - i)
            for i in range(f - 1)
        )
        disconnect = small + F(comb(b, 2), f * (b - f)) * miss * rho
        row(low, high, b, f, F(eta), miss, disconnect)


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
            gaps = [
                (d * n - 2 * edge_bounds[h - 1][n], n) for n in range(d + 1, 2 * d + 1)
            ]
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
        dis = F(comb(b, 2), 2 * (b - 2)) * q * (2 * q) ** (
            b - 2
        ) + b * singleton_weight * q ** (b - 1)
        miss = (F(100, 99) * q**b / eta) ** b
        surplus = (low / b - F(1, 100)) * (
            1 - dis - eta - F(65536) * high * miss / (2 * b)
        ) - 1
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
                "lower": quantity(low),
                "upper": quantity(high),
                "block_size": b,
                "reserve": quantity(eta),
                "surplus": quantity(surplus),
                "disconnection_bound": quantity(dis),
                "pair_probability_bound": quantity(miss),
            }
        )


def density_localisation():
    """Relative losses, the denser random quotient, and the linked density test."""
    eta0 = F(1, 100000)
    # For the last large-order split, n/U may be arbitrarily close to one.
    contraction = F("0.8")
    check(contraction < F(".991") ** 24, "decay between successive split sizes")
    check(
        3 * eta0 / (1 - F(".991")) + F(".0001") < F(".0035"), "cumulative density loss"
    )
    check(
        F(2, 3) + F(".001") < contraction and F(".75") + eta0 < contraction,
        "balanced split orders",
    )
    check(F(".8") < F(".90") ** 2, "separator series")
    check(
        exp_upper(U0) / 10**325 < F(".00001")
        and F(".00001") / (1 - F(".9")) <= F(".0001"),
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
        F(1, 4) / 4 == F(1, 16)
        and F(1, 2) * F(99, 100) / 16 - F(8, 512) - F(1, 2000) > F(1, 100),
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
        F(".9965") * F("10.35") / 2 > F("5.15")
        and F(".9965") * F("13.1") / 2 > F("6.49"),
        "bounded junction and district entry",
    )
    check(
        F(".9965") * JUNCTION / 2 == F("5.15")
        and F(".9965") * DISTRICT / 2 == F("6.49"),
        "sharp prices at the stated retention",
    )
    RESULTS["localisation"] = {
        "retention": quantity(F(".9965")),
        "summed_loss_upper": quantity(3 * eta0 / (1 - F(".991")) + F(".0001")),
        "junction_intake": quantity(JUNCTION),
        "district_density_intake": quantity(DISTRICT),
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
        F(9, 2) + (F(4**2 - 3**2, 6) + F(5, 3)) + (F(8**2 - 4**2, 4) + 4) + 10
        == F(100, 3),
        "edge count through ten times the link order",
    )
    check(
        F(-3, 2) + F(1, 6) + 1 <= F(7, 6) and F(7, 6) + (F(46, 3) - 10) / 4 <= 3,
        "integer peeling endpoints",
    )


def local_schedules():
    """Test rare-event margins and sum both complete fractional sampling schedules."""
    z = F(".174")
    for d, eta, c in [(7, F(".17"), F("2.8")), (49, F(".165"), F("2.75"))]:
        check(eta * (1 + F(1, d * (d + 1))) < z, "union probability")
        check(F("1.60") * eta / c + F(".0001") < F(".0973"), "tested separator")
        check(
            F(49, 16) * F(".0981") < 1 and 1 - 2 * F(".0981") > F(".803"),
            "fractional extraction at a separator",
        )
        check(
            F("13.1") * eta / c + F(".0001") < F(".796") and F(".7981") < F(".803"),
            "tested greedy predecessors",
        )
        check(
            F(".999") * F(".073") - F(".803") * z / 2 > F(".001")
            and 2 / c + F(".002") < F(".7295") < F(".803") - F(".073"),
            "private branch capacity",
        )
    check(
        1 - F(".18") - 1 / F("1.60") > F(".19") and 2 * F(".18") + 1 / F("1.60") < 1,
        "two dominating sets and the crossing certificate",
    )
    check(F("13.1") * F(".82") / 2 > F(16, 3), "dense routing subgraph")
    check(F(".82") * F("1.6") > 1, "distinct external anchors")
    eps = F(".001")
    check(
        eps**2 / (2 * (1 + eps)) > F(1, 3 * 10**6)
        and 1 - exp_upper(-eps) > eps * (1 - eps),
        "label windows and stopped potential",
    )
    check(
        F(1, 2 * 1001 * 1000) > F(1, 3000000)
        and F(".0007") / (3 * 10**6 * 300) > F(1, 10**13),
        "exponential test margins",
    )
    check(
        F(".999") < 1 - eps / 2 and F(".18") - z > F(".001"),
        "allocation and union tails",
    )
    # Each comparison e^(a u)>K u^b holds thereafter by differentiation.
    for rate, coeff, power in [
        (1, 10**21, 2),
        (1, 12 * 10**11, 2),
        (F(1, 10), 10**9, 0),
        (F(1, 5), 4 * 10**26, 4),
        (F(3, 5), 4 * 10**41, 5),
    ]:
        eventually(rate, U0, coeff, power)
    check(2 * 110000000**2 < 3 * 10**16, "number of plane lines")
    schedule_report = RESULTS["small_graph_schedules"] = {}
    for online in (False, True):

        def stage(j):
            if online:
                return 73 if j == 0 else 16384 * 256 ** (j - 1)
            return [7, 49][j] if j < 2 else 512 * 8 ** (j - 2)

        eta0, eta1 = F(".17"), F(".165")
        c0, c1 = F("2.8"), F("2.75")
        total = F(0)
        rate = F(1001, 999)
        stages = []
        cut = 12
        for i in range(cut):
            d = stage(i)
            r = F(2) if i == 0 else (c0 if i == 1 else c1) / stage(i - 1)
            cost = rate * r * log_upper(d * (d + 1) / (eta0 if i == 0 else eta1))
            stages.append(
                {
                    "order": d,
                    "threshold_per_H": quantity(r),
                    "offer_demand_upper_per_H": quantity(cost),
                }
            )
            total += sqrt_up(cost) if online else cost
        d = stage(cut)
        g = 256 if online else 8
        a, b = log_upper(d * (d + 1) / eta1), log_upper(g * g)
        if online:
            y = F(1, 16)
            tail = sqrt_up(rate * c1 / stage(cut - 1)) * (
                a / (1 - y) + b * y / (1 - y) ** 2
            )
            full = (1 + eps) * (
                total + tail + sqrt_up(F(1, 50000)) + F(1, 10**7)
            ) ** 2 + F(1, 10**7)
        else:
            y = F(1, g)
            tail = rate * c1 / stage(cut - 1) * (a / (1 - y) + b * y / (1 - y) ** 2)
            full = (1 + eps) * (total + tail + F(1, 50000) + F(1, 10**7)) + F(1, 10**7)
        limit = (PAINT_DELETION if online else OFFLINE_DELETION) - F(".001")
        check(full < limit, "entire stage budget")
        check(
            full < F("30.775528" if online else "16.405868"), "displayed stage envelope"
        )
        if not online:
            check(
                total + tail + F(1, 50000) + 2 * F(1, 10**7) < F("16.390"),
                "ordinary deterministic stage bins",
            )
        schedule_report["paint" if online else "list"] = {
            "first_twelve": stages,
            "tail_upper_in_summed_units": quantity(tail),
            "total_upper_per_H": quantity(full),
        }
        if not online:
            schedule_report["ordinary"] = {
                "total_upper_per_H": quantity(
                    total + tail + F(1, 50000) + 2 * F(1, 10**7)
                )
            }

    check(
        F(1, 300) < min(F(1, 256) * F("2.75") / F("2.8"), F("2.8") / (2 * 73)),
        "successive thresholds",
    )
    check(
        256 * F("2.8") < 1100 and 2 * 73 < 1100 and F("2.75") * F(512, 49) < 1100,
        "last plane order and quotient rounding",
    )
    check(
        all(73 % i for i in range(2, 9))
        and 49 == 7**2
        and 512 == 2**9
        and 16384 == 2**14
        and 256 == 2**8
        and 8 == 2**3,
        "stage plane orders",
    )
    check(
        F("2.8") / (2 * 7) <= F(1, 4) and 2 * 10**5 * 16 * U0 < exp_lower(U0),
        "at most log H stages",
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
    check(
        2 * (F("1.5") + 6 * F("1.005")) + F("1.25")
        < F("16.35")
        < OFFLINE_DELETION - F(".002"),
        "hereditary density and peeling",
    )
    check(6400**2 / F(".25") ** 2 + F(9, U0) < 7 * 10**8, "peeling enlargement")
    check(
        91 * 7 * 10**8 * 10**32 * (10**14 + 12 + 4 * 3 * 10**16) < 10**61,
        "snapshot size",
    )
    eventually(F(2, 5), U0, 2 * 10**61, 6)
    eventually(F(2, 5), U0, 2 * 10**109, 4)
    eventually(1, U0, 10**20, 2)
    eventually(F(4, 5), U0, 10**6, 1)
    # Compact districts keep the union of all active districts small enough.
    gamma = 16 * (1 - F(2, 13)) - 13
    check(
        2 * (13 * 6400 * sqrt_up(F(32, 10**14)) + F(416, 10**14 * U0)) < gamma
        and F(60 * 16, 10**14) < gamma / 2,
        "compact district reduction",
    )
    mu, ell = F("6.49"), F("2.11")
    check(
        mu >= 2 * ell and mu**2 - 2 * mu * ell > (2 * F("5.12") - mu) ** 2,
        "density of district core",
    )
    check(
        F("5.12") - F(".03") > 5 * F("1.01") and F("2.10") - F(".03") > 2 * F("1.01"),
        "district routing after sample",
    )
    check(
        F("2.1") * F(".029") / 10**14 > F(90, 10**16 * 27) and 27**2 < U0,
        "district sample density",
    )
    check(
        F("2.1") * F(".029") / 10**100 > F(90, 10**104 * 27),
        "larger district's sampled clique",
    )
    eventually(1, U0, 2 * 10**104, 4)
    check(
        1 / (1 + 2 * F("5.15")) == F(10, 113) > F(2, 27)
        and 1 / (1 + 2 * F("5.25")) == F(2, 23),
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
    check(
        F(".01") * F(200) > 1 and F("1.01") + F(".01") < F("1.03"), "boundary allowance"
    )
    check(6400**2 / F(".01") ** 2 + F(200, U0) < 5 * 10**11, "boundary exceptional set")
    check(
        2 * F("92") < 200 and 2 * F(1, 10**8) + F(4, 10**10) < F(".001"),
        "head reserve tails",
    )
    check(
        7 * 10**8 * (10**100 + 12 * (3 * 10**16 + 4) + 24 * 5 * 10**11 + 200 * 12**2)
        < 2 * 10**109,
        "one junction, its paths, and the extra boundary exceptions",
    )
    check(
        7 * 10**8 * (24 * 5 * 10**11 + 200 * 12**2 + 24) < 10**61,
        "additional exceptions in the many-district bound",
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
    check(
        F("2.1") - F(".03") > 2 * (1 + F(".01"))
        and F(".03") + 2 + 2 * F(".01") < F("6.49"),
        "routing pairs and private neighbours",
    )
    check(
        F(110000001) * 2 * 30000000 / F(".002") < 10**21
        and 2 * (2 + F(10, 8) * F("1.402")) * F("1.402") + 4 < 100,
        "private label rounding and enumerated neighbourhood tests",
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
        prices.extend(
            reserved_cost(mode, k, p, s) for s in SIGMAS if names > (s + 2) * k + PAD
        )
    return min(prices) if prices else None


def two_part_extraction(mode, k, p, names):
    """Comparison price for two-vertex parts with the fixed reservation factor."""
    if mode == "C":
        return 2 * k if names > F(49, 16) * k + PAD else None
    if names <= 4 * k + PAD:
        return None
    price = F(5, 2) * k
    if F(3, 2) * p <= k <= 8 * p and names > 18 * k + PAD:
        a = F(8, 15)
        average = a * k / 2 + a * p - a * a * p * p / (2 * (1 - a) * k)
        price = min(price, 2 * k + average + F(1, 10**6) * p)
    return price


def combine(mode, k, p, N, x, E):
    """Price J for connectivity followed by any admissible footprint deletion."""
    if mode == "C" or N <= 6 * k + PAD or N - 3 * k - PAD <= (x + F(".001")) * p:
        return E + x * p
    return min(
        E + x * p,
        F("1.03") * p + (x + F(".002")) * p * N / (N - 3 * k - PAD) + F(".002") * p,
    )


def child_price(mode, t):
    return F(t, 2) + F("1.501") if mode == "C" else F("2.5") * t


@lru_cache(None)
def effective_row(mode, d, root, N, step=5, return_inputs=False):
    """Return the child input and point-load fraction for a feasible plane row."""
    t = d + 1 + root
    p = 1 + root
    x = PAINT_DELETION if mode == "P" else OFFLINE_DELETION
    if step < 4:
        x = F("32.371") if mode == "P" else F("18.011")
    price = (
        extraction if step >= 3 or (step >= 1 and mode == "C") else two_part_extraction
    )
    load_fraction = F(d + 1, d * d + d + 1)
    top = F(0)
    charged = x * p
    if not root and mode != "C":
        top = price(mode, t, p, N)
        if top is None:
            return None
        charged = combine(mode, t, p, N, x, top) if step >= 5 else top + x * p
    if not root and mode == "C" and F(10, 113) * N <= t + PAD:
        return None
    remaining = N - charged
    probe = price(mode, 2 * p, p, remaining)
    if probe is None or remaining - probe <= 33 * p + PAD:
        return None
    erasure = private_cost(F(d * (d + 1), 2), 1, mode) * p + F(".001") * p
    cleaned = remaining - probe - erasure
    out = price(mode, t, p, cleaned)
    if out is None:
        return None
    junction = (
        JUNCTION * (t - 1) if step >= 2 else F("21.34") * (t - 1) + F("2.02") * p
    ) + PAD
    if cleaned - out <= junction or N - top <= junction:
        return None
    if return_inputs:
        return remaining, cleaned
    debit = combine(mode, t, p, cleaned, x, out) if step >= 5 else out + x * p
    return cleaned - debit, load_fraction


def passes(mode, d, root, N, R, child, step=5):
    net = effective_row(mode, d, root, N, step)
    if not net:
        return False
    rest, load_fraction = net
    return rest > (R + child) * load_fraction + PAD


def first_on_grid(predicate, scale=100):
    """Least mesh value satisfying the monotone intake inequalities up to 500."""
    lo, hi = 0, 500 * scale
    if not predicate(F(hi, scale)):
        return None
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if predicate(F(mid, scale)):
            hi = mid
        else:
            lo = mid
    return F(hi, scale)


def planes():
    """Search the finite designs and certify both levels of each winning row."""
    orders = (1, 2, 3, 4, 5, 7, 8, 9)
    winners = {}
    for mode in ("C", "L", "P"):
        x = PAINT_DELETION if mode == "P" else OFFLINE_DELETION
        candidates = []
        roots = []
        for dr in orders:
            c = child_price(mode, dr + 2)
            R = first_on_grid(lambda n: passes(mode, dr, True, n, n, c), 10**6)
            check(R is not None, "every listed recursive order has been compared")
            roots.append((R, c, dr))
            for dt in orders:
                B = first_on_grid(lambda n: passes(mode, dt, False, n, R, c), 10**6)
                if B is not None:
                    candidates.append((B, dr, dt, R))
        B, dr, dt, R = min(candidates)
        one = []
        for d in orders[1:]:
            price = F(2) if mode == "C" else F("2.5")
            v = first_on_grid(lambda n: passes(mode, d, False, n, 2 * n, price))
            if v is not None:
                one.append((v, d))
        # d=1 has 2*l>1. d>=10 is dominated in both screens.
        check(JUNCTION * 10 + x > B, "all larger final planes")
        outer_floor = JUNCTION * 10 + x + (26 if mode != "C" else 0)
        check(outer_floor > min(one)[0], "all larger one-level planes")
        lower = 2 * x + JUNCTION * 11 + (32 if mode != "C" else 0)
        check(
            any(r < lower and c <= child_price(mode, 12) for r, c, _ in roots),
            "all larger recursive planes",
        )
        check(
            B < min(one)[0] and R > 8 * (dr + 2) + PAD,
            "one-level comparison and child extraction intake",
        )
        # The last inequality covers the BKT dichotomy. Elementary list/paint needs 4t.
        winners[mode] = (B, dr, dt, R)
        expected = {
            "C": ("67.583251", 4, 4, "106.678251", "78.13", 5, "67.584"),
            "L": ("87.992509", 4, 4, "130.636867", "97.53", 5, "87.993"),
            "P": ("130.723273", 5, 5, "202.935109", "141.28", 7, "130.724"),
        }
        top, rd, td, root, level, order, uniform = expected[mode]
        check(
            (B, dr, dt, R) == (F(top), rd, td, F(root))
            and min(one) == (F(level), order),
            "published designs and coefficients",
        )
        check(B + F(".000003") < F(uniform), "uniform theorem rounding")
        c = child_price(mode, dr + 2)
        fine = first_on_grid(
            lambda n: passes(
                mode, order, False, n, 2 * n, F(2) if mode == "C" else F(5, 2)
            ),
            10**6,
        )
        check(
            fine == F({"C": "78.120884", "L": "97.529926", "P": "141.271481"}[mode]),
            "one-level finer mesh",
        )
        check(
            fine + F(".000003") < F(level),
            "uniform conversion for the one-level coefficient",
        )
        results = {}
        for kind, root_flag, input_value, d in (
            ("outer", False, B, dt),
            ("rooted", True, R, dr),
        ):
            rest, load = effective_row(mode, d, root_flag, input_value)
            M, V = effective_row(mode, d, root_flag, input_value, 5, True)
            slack = rest - (R + c) * load - PAD
            check(slack > 0, "strict final child inequality")
            results[kind] = {
                "order": d,
                "input": grid_input(input_value),
                "M": quantity(M),
                "V": quantity(V),
                "available_child_input": quantity(rest),
                "point_fraction": quantity(load),
                "slack_after_padding": quantity(slack),
            }
            t = d + 1 + int(root_flag)
            p = 1 + int(root_flag)
            top = (
                F(0)
                if root_flag or mode == "C"
                else extraction(mode, t, p, input_value)
            )
            e1 = extraction(mode, 2 * p, p, M)
            e2 = extraction(mode, t, p, V)
            results[kind].update(
                {
                    "initial_connectivity_loss": quantity(top),
                    "initial_combined_loss": quantity(input_value - M),
                    "probe_extraction_loss": quantity(e1),
                    "overlap_deletion_loss": quantity(M - e1 - V),
                    "piece_extraction_loss": quantity(e2),
                    "piece_combined_loss": quantity(V - rest),
                    "compact_district_slack_after_padding": quantity(
                        M - e1 - 33 * p - PAD
                    ),
                    "first_junction_slack_after_padding": quantity(
                        input_value - top - JUNCTION * (t - 1) - PAD
                    ),
                    "piece_junction_slack_after_padding": quantity(
                        V - e2 - JUNCTION * (t - 1) - PAD
                    ),
                }
            )
        RESULTS.setdefault("plane_bounds", {})[MODE[mode]] = {
            **results,
            "uniform": quantity(uniform),
            "child_price": quantity(c),
            "one_level_order": order,
            "one_level_fine_input": grid_input(fine),
            "one_level_uniform": quantity(level),
            "rooted_candidates": [
                {"order": d, "R": grid_input(v), "child_price": quantity(cost)}
                for v, cost, d in roots
            ],
        }
    return winners


def comparison(winners):
    """Recompute each cumulative comparison with the same coarser grid."""
    orders = (1, 2, 3, 4, 5, 7, 8, 9)
    for step in range(6):
        values = []
        for mode in ("C", "L", "P"):
            rows = []
            for dr in orders:
                child = (
                    child_price(mode, dr + 2)
                    if step == 5
                    else (2 if mode == "C" else F(5, 2)) * (dr + 2)
                )
                R = first_on_grid(lambda n: passes(mode, dr, True, n, n, child, step))
                if R is None:
                    continue
                for dt in orders:
                    B = first_on_grid(
                        lambda n: passes(mode, dt, False, n, R, child, step)
                    )
                    if B is not None:
                        rows.append(B)
            values.append(min(rows))
        comparison_table = (
            ("98.89", "113.66", "154.16"),
            ("90.82", "113.66", "154.16"),
            ("75.10", "107.41", "149.35"),
            ("75.10", "105.69", "148.17"),
            ("69.93", "100.54", "143.54"),
            ("67.59", "88", "130.73"),
        )
        check(
            values == list(map(F, comparison_table[step])),
            "displayed cumulative comparison",
        )
        names = (
            "two-part prefix",
            "ordinary boundary repair",
            "localised junction",
            "refined prefix",
            "small-graph budgets",
            "joint reserve and local child",
        )
        RESULTS.setdefault("cumulative_progression", []).append(
            {
                "estimates": names[step],
                **{name: quantity(v) for name, v in zip(MODE.values(), values)},
            }
        )
    for mode, bounds in [
        ("C", ("51.161", "46.159", "73.834", "63.831")),
        ("L", ("67.157", "57.897", "97.792", "79.263")),
        ("P", ("93.975", "83.037", "141.351", "119.476")),
    ]:
        B, dr, dt, R = winners[mode]
        observed = effective_row(mode, dt, False, B, 5, True) + effective_row(
            mode, dr, True, R, 5, True
        )
        check(
            all(w >= F(v) for w, v in zip(observed, bounds)),
            "four displayed input thresholds",
        )
    for mode, old, new in [
        ("L", ("9.241", "11.462"), ("19.699", "20.358")),
        ("P", ("9.495", "11.747"), ("36.032", "37.267")),
    ]:
        x = PAINT_DELETION if mode == "P" else OFFLINE_DELETION
        for k, s, t in zip((4, 5), old, new):
            e = extraction(mode, k, 1, F(100))
            check(
                e <= F(s) and combine(mode, k, 1, F(100), x, e) <= F(t), "100P example"
            )


def boundary_rows():
    # Cubic Bernstein certificates for the lower intake rows, including the zero-loss endpoint.
    reported = map(F, ("284243/1638400", "6683/393216", "36019/4915200", "0"))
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
        RESULTS.setdefault("bernstein_intakes", []).append(
            {
                "intake": quantity(A),
                "extra_loss": quantity(c),
                "minimum_coefficient": quantity(min(mins)),
            }
        )
        check(A - 2 - c >= 2, "primary colours fit")
    check(
        (F(7, 6) ** 3 / 2) ** 128 < F(1, 2)
        and ((F(89, 85) ** 7) * F(5, 6) ** 2) ** 64 < F(1, 2),
        "two reserve tails",
    )
    check(
        F(295, 2744) - F(179, 784) ** 2 / (4 * F(15, 112)) == F(3359, 329280) > 0,
        "6.25 intake polynomial",
    )
    check(F(20000, 5000) >= 4 and exp_lower(1) > 2, "union of forbidden lists")
    eventually(F(1, 2), U0, 10**9, 1)
    # Rounding the additive constant, from H>exp(755) and A0=ceil(exp(735)).
    check(
        (1000 + F(1500) / exp_lower(U0)) / (exp_lower(20) - 1 / exp_lower(U0))
        < F(".000003"),
        "conversion to actual Hadwiger number",
    )
    check(
        exp_lower(1) > 2 and exp_upper(1) < 3 and 2 * (F("49.99")) < 1000,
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
    RESULTS["cut_certificate_examples"] = {
        "labelled_graphs": graph_count,
        "connected_graphs": connected_count,
    }


def endpoint_certificates():
    """Uniform margins not apparent from the rounded tables.

    Each call to eventually checks the endpoint and the sign of the logarithmic
    derivative. The very small endpoint comparisons below are normalized, so
    no floating-point evaluation of exp(735) is involved.
    """
    u = U0
    h = exp_lower(u)
    eps = F(".001")
    omega_ratio = F(1) / exp_lower(F(u, 10))
    check(omega_ratio < F(1, 10**8), "relative head deviation")
    for amount, denom in [
        (F("30.791"), 80),
        (2 * F("30.792"), 200),
        (F("91.001"), 200),
        (F(16), 200),
    ]:
        check(
            2 * (amount + 2 * omega_ratio) < denom,
            "lower and upper binomial denominators",
        )
    eventually(F(4, 5), u, 2000, 1)
    check(
        exp_lower(u) > 20 and 4 * u + log_upper(20) < exp_lower(F(4, 5) * u) / 200,
        "all finite exceptional vertex tests",
    )
    check(F(".01") > 3 * omega_ratio + F(12) / h, "old boundary and integer allowances")
    check(
        2 * omega_ratio + 4 / h < F(".001"),
        "additive reserve on a set of at most 90P vertices",
    )
    check(
        (F("6.49") - 2) / 2 > F("2.10"), "density after removing all district terminals"
    )
    check(F(".03") - 2 / h > F(".029"), "sample-size floor and induced density")
    check(
        F(13 * 12) * h > 10**14 * u and (13 - 1 / h) / 2 > F("6.49"),
        "compact district termination",
    )
    check(1 + F(6400**2) * 16 * u + 8 < 7 * 10**8 * u, "enlargement by incidence")
    check(
        1 + F(10**16) * u * u < F(10**16) * u * u * F("1.001"), "group-count rounding"
    )
    g = 10**16 * u**2 + 1
    check(F(g * (g + 1), 2) <= 10**32 * u**4, "number of scheduled district rounds")
    check(
        F(2) * (1 / (F(10**16) * u**2) + 1 / h) < eps,
        "scheduled branches and extra pairs",
    )
    # More than 0.19k neighbours on its own side lets a logarithmic sample dominate.
    check(
        F(19, 100) * 10 > 1 and F(".82") * F("1.60") > 1,
        "domination union bound and order",
    )
    check(F(".18") - F(".174") >= F(".006"), "two-family cut test tail")
    check(
        F(".999") * F(".073") - F(".803") * F(".174") / 2 > F(".001"),
        "mass lost in a private copy",
    )
    check(F(".999") <= 1 - F(".001") / 2, "log(1+theta)/theta lower bound")
    check(
        2 * (110000000 * u + 1) * 300 * 10**5 * u / h < F(".002"),
        "integer point-load error at the last small-graph stage",
    )
    check(F(8) * h <= F("1.60") * 8 * h, "minimum ambient cut scale")
    check(
        (8 * u + 4) * exp_upper(F(-3, 5) * u) < F(1, 4),
        "union of scheduling and cleanup failures",
    )
    check(2 * F(10**5) * u < 4 ** (u - 2), "number of sampling and cleanup stages")
    check(u / exp_lower(F(u, 2)) < F(1, 10**7), "rounding the sum of root demands")
    # The ceiling and stage-count errors decrease with u above this endpoint.
    check(
        F(20000) * (2 + 2 * (u + 4)) + 4 < F(".001") * h, "ordinary extraction overhead"
    )
    check(3 * F(2) * omega_ratio + 9 / h < F(".001"), "per-parent prefix overhead")
    check(
        1 + F(1, 100) <= F("1.03") and F("1.02") + F("0.001") < F("1.03"),
        "ordinary sum and joint price at integral input",
    )
    # The refined prefix lower means use Q <= 12P. The historical fixed prefix
    # in the comparison has a smaller 10^-6 P buffer.
    check(3 * omega_ratio + 9 / h < F(1, 10**6), "comparison prefix rounding")
    check(
        F(1, 6) + F(".01") < F(1, 3) and F(4, 17) + F(".01") < F(2, 7),
        "Hoeffding repair in the 8 and 25/4 intake columns",
    )
    check(
        F(8) - 2 - 2 / F(4) > 4 and F(25, 4) - 2 - F(1, 28) > 4,
        "secondary palette fits in the two special repair columns",
    )
    for intake, extra in ORDINARY_ROWS:
        check(intake - 2 - extra >= 2, "all secondary palettes fit")
    check(F(".9965") * F("10.34") / 2 > F("5.15"), "stated 10.34 junction intake")
    check(F(16, 3) > F(21, 4), "routing in the small-graph remainder")
    check(
        exp_lower(u) * F(".015") > 20000 * (2 + 2 * (u + 4)) + 1000,
        "integral tests on active rows",
    )
    check(
        F(".12") * h > 10 * (u + 4) * 20000 / F(".001"),
        "child overhead on the winning designs",
    )
    # The parent loads on all compared planes exceed n/10 when n is active.
    check(
        all(
            F(d + 1, d * d + d + 1) - F(d + 1, h) > F(1, 10)
            for d in (1, 2, 3, 4, 5, 7, 8, 9)
        ),
        "minimum child size and significance of integer rounding",
    )
    check(
        F("4.94") * 100 <= 5 * 100 - 6 and 4 * (5 * 100 - 6) == 20 * (100 - 1) - 4,
        "Reed-Wood intake and paint budget at the left endpoint",
    )
    check(
        F(38, 1) / (F("21.5") * 65536) < F(".00004"),
        "conditional internal degree margin",
    )
    check(
        all(50 < 3 * b for b in (21, 24, 31, 34, 35, 37, 38)),
        "number of finite blocks",
    )
    check(
        F(1000) + (500 + 28 + 20) * 10 < F(".015") * h,
        "rounding point loads in the induction",
    )
    check(
        1000 * (1 + 1 / h) + 500 / h < F(".000003") * (exp_lower(20) - 1 / h),
        "uniform conversion for every tested coefficient",
    )
    check(exp_lower(F(u, 5)) > 12 * u, "probability of a fixed high leaf")
    check(30 * 2 < F(6400, 4), "low-degree choice in the incidence theorem")
    check(2 * F(".9965") >= 1, "average degree remains above the clique rank")
    check(
        F("99.417") - F("67.584") == F("31.833")
        and F("2.95") < 200 / F("67.584") < F("2.97"),
        "ordinary benchmark comparison",
    )
    RESULTS["strict_finite_coefficients"] = [
        {"positive_h_at_most": "33", "coefficient": quantity(10)},
        {"positive_h_at_most": "65535", "coefficient": quantity(20)},
        {"positive_h_at_most": "exp(760)", "coefficient": quantity("49.99")},
    ]
    RESULTS["ordinary_extraction"] = [
        {"intake": quantity(a), "extra_loss_per_k": quantity(c)}
        for a, c in ORDINARY_ROWS
    ]
    RESULTS["prefix_examples"] = {
        MODE[mode]: [
            {
                "connectivity_per_P": k,
                "separate_extraction_per_P": quantity(extraction(mode, k, 1, F(100))),
                "joint_price_per_P": quantity(
                    combine(mode, F(k), F(1), F(100), x, extraction(mode, k, 1, F(100)))
                ),
            }
            for k in (4, 5)
        ]
        for mode, x in (("L", OFFLINE_DELETION), ("P", PAINT_DELETION))
    }


def main():
    """Run the certificates and create the report adjacent to this program."""
    global CHECKS
    CHECKS = 0
    RESULTS.clear()
    density_localisation()
    local_schedules()
    structural()
    cut_examples()
    boundary_rows()
    density_certificate()
    small_density_bounds()
    winners = planes()
    comparison(winners)
    endpoint_certificates()
    RESULTS["arithmetic"] = (
        "Integer and rational tests with outward transcendental enclosures."
    )
    RESULTS["checks_passed"] = CHECKS
    RESULTS["scope"] = (
        "Numerical certificates and finite graph examples. The general graph arguments are analytic."
    )
    encoded = json.dumps(RESULTS, sort_keys=True, indent=2, allow_nan=False) + "\n"
    target = Path(__file__).resolve().with_name("verification_results.json")
    # Replacing a complete temporary file makes repeated and concurrent runs safe.
    with TemporaryDirectory(prefix=".bounds-", dir=str(target.parent)) as tempdir:
        artifact = Path(tempdir) / target.name
        artifact.write_text(encoded, encoding="ascii")
        artifact.replace(target)
    for name, row in RESULTS["plane_bounds"].items():
        print(
            "{}: uniform {:.3f}, large-order {:.6f}, one-level {:.2f}".format(
                name,
                row["uniform"]["approx"],
                row["outer"]["input"]["approx"],
                row["one_level_uniform"]["approx"],
            )
        )
    print("{} checks passed. Wrote {}.".format(CHECKS, target.name))


if __name__ == "__main__":
    main()
