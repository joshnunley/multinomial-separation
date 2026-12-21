"""Independent exact diagnostics. No simulation and no floating-point arithmetic."""
from fractions import Fraction as F
from itertools import product
from random import Random


def require(test, label):
    if not test:
        raise ValueError(label)


def tr(a):
    return tuple(zip(*a))


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in tr(b)) for row in a)


def add(a, b, k=1):
    return tuple(tuple(x+k*y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def dot(a, b):
    return sum(x*y for r, s in zip(a, b, strict=True) for x, y in zip(r, s, strict=True))


def gram(a):
    return mm(tr(a), a)


def bracket(k, b, x, y, u, v):
    return dot(k, gram(u)) - dot(add(k, b, -1), mm(tr(x), y)) - dot(b, mm(tr(u), v))


def matrices():
    rng = Random(20261221)

    def draw():
        return tuple(tuple(F(rng.randrange(-4, 5), 3) for _ in range(2)) for _ in range(2))

    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    for _ in range(120):
        a, b, x, y = gram(draw()), gram(draw()), draw(), draw()
        k = add(a, b)
        u, v = mm(rot, x), mm(tr(rot), y)
        direct = bracket(k, b, x, y, u, v) + bracket(k, b, y, x, v, u)
        squares = dot(a, gram(add(x, y, -1))) + dot(b, gram(add(u, v, -1)))
        require(direct == squares >= 0, "two-replica identity")
    # The sign can fail on a negative overlap, or without the gradient Gram identity.
    require(bracket(((1,),), ((-1,),), ((1,),), ((1,),), ((1,),), ((-1,),)) < 0,
            "negative-overlap control")
    require(bracket(((1,),), ((0,),), ((1,),), ((1,),), ((0,),), ((0,),)) < 0,
            "unequal-Gram control")
    # k=1/4, H^T H=diag(4,9), W has rank one. Complete in the complement.
    h = ((2, 0), (0, 3), (0, 0), (0, 0))
    j = ((F(1, 4), 0), (0, F(1, 9)))
    w = ((4, 2), (2, 1))
    q0 = mm(h, mm(j, w))
    extra = ((0, 0), (0, 0), (1, F(1, 2)), (0, 0))
    q = add(q0, extra)
    require(mm(tr(h), q) == w and gram(q) == add(gram(q0), gram(extra)), "completion")
    require(gram(q)[0][0] == 4*gram(q)[1][1] == 2*gram(q)[0][1], "singular target")
    require(mm(tr(h), mm(h, mm(w, j))) != w, "wrong inverse side")
    print("Checked 120 exact matrix identities, rank-one completion and three negative controls.")


def coupling():
    d = F(1, 4)
    # An isometric choice R=N/2 realizes all cross equalities on this finite grid.
    for x, y, a, b in product(range(-3, 4), repeat=4):
        require((a*F(x, 2)+b*F(y, 2))**2 == d*(a*x+b*y)**2, "mixed moment")
    # Two noises are opposite. The individual costs fit with identical residuals.
    x, y, r, s = 2, -2, 1, 1
    require(r*r <= d*x*x and s*s <= d*y*y and (r+s)**2 > d*(x+y)**2, "bad coupling")
    # Directional caps along the two axes miss the positive off-diagonal.
    m = ((1, 1), (1, 1))
    require(m[0][0] <= 1 and m[1][1] <= 1 and dot(m, ((2, 1), (1, 2))) > 4, "prices")
    print("Checked a common coupling. Independent budgets and coordinate prices can fail.")


def splits():
    # Vertices at -1 and 1. A nonvertex pair has overlapping supports.
    for i, j in product(range(11), repeat=2):
        if i == j:
            continue
        p, q = (10-i, i), (10-j, j)
        require(any(p[a] and q[b] for a, b in ((0, 1), (1, 0))), "specified pair")
    # Winner by a strictly positive nonlinear mark gap need not retain a winning vertex.
    vertex_scores = (0, 1)
    mark_bonus = 1
    require(F(sum(vertex_scores), 2)+mark_bonus > max(vertex_scores), "one-sign gap")
    # Coarse partition at 1/8, both remaining pairs split jointly at 7/16.
    prices = {(0, 0, 0): F(0), (0, 1, 1): F(1, 8), (0, 0, 1): F(1, 2),
              (0, 1, 0): F(1, 2), (0, 1, 2): F(7, 16)}
    for p, q in product(prices, repeat=2):
        pairs = list(zip(p, q))
        common = tuple(pairs.index(a) for a in pairs)
        common = tuple(list(dict.fromkeys(common)).index(a) for a in common)
        require(prices[common] <= max(prices[p], prices[q]), "refinement")
    tau = [min(d for p, d in prices.items() if p[i] != p[j])
           for i, j in ((0, 1), (0, 2), (1, 2))]
    require(tau == [F(1, 8), F(1, 8), F(7, 16)], "hierarchy")
    require(tau[-1] < prices[(0, 0, 1)], "testing only binary splits missed an earlier split")
    print("Checked specified-pair assignments and a synthetic five-partition price table.")


def scores():
    # Exponentiated logits are positive integers. Multiplication by m on a tied
    # winning group corresponds to a score increase of log m on that group.
    for a, b, c, m in product(range(1, 5), repeat=4):
        z = m*(a+b)+c
        full = (F(a*m, z), F(b*m, z), F(c, z))
        local = (F(a, a+b), F(b, a+b), F(0))
        require(sum(full) == sum(local) == 1, "normalization")
        require(sum(abs(x-y) for x, y in zip(full, local)) == 2*full[2], "outside loss")
        require(0 < F(c, (m+1)*(a+b)+c) < full[2], "strict at every finite step")
    # Without a strict win, mass on a tied outsider persists.
    require(F(1, 3) == F(100, 300) > 0, "false split")
    # Off-shell games need two different orders even on trivial cells.
    game = ((0, 1), (1, 0))
    require(max(map(min, tr(game))) == 0 < min(map(max, game)), "min-max order")
    print("Checked 256 exact softmax rescalings, a persistent tie and strict weak duality.")


if __name__ == "__main__":
    matrices()
    coupling()
    splits()
    scores()
    print("Exact diagnostics passed.")
