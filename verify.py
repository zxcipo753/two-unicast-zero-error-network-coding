"""Finite checks for the two-unicast paper. Requires main.tex and Python 3.8+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from pathlib import Path


def check(test, label):
    if not test:
        raise AssertionError(label)


SIZE = dict(C=24, X=12, Y=12, K=24, P_C=24, P_X=12, P_Y=12, Q_B=24, Q_C=24)
OWNER = {i: "L" if i in ("C", "X", "P_Y", "Q_B", "Q_C") else "R" for i in SIZE}
OTHER = {"L": "R", "R": "L"}
BUDGET = {"L": 168, "R": 168}
CORE = dict(A=(26, "C X"), B=(24, "C Y"), U=(12, "C X Y"), V=(21, "X Y"),
            W=(24, "C X Y K"), F_C=(24, "A B P_C"), F_X=(12, "A B P_X"),
            F_Y=(12, "A B P_Y"), F_K=(24, "W A U Q_B Q_C"))
OBS = dict(C="F_C P_C", X="F_X P_X", Y="F_Y P_Y", K="F_K Q_B Q_C",
           P_C="F_C W X Y K", P_X="F_X W C Y K", P_Y="F_Y W C X K",
           Q_B="F_K Q_C W B U", Q_C="F_K Q_B W C V")
PATTERN = {"Z": "O_i E_i", "I": "Z_i E_i", "T": "Z_i i"}


def manuscript():
    """Compare the printed data with the templates expanded below."""
    source = Path(__file__).with_name("main.tex").read_text(encoding="utf8")
    for item in ("b=(168,168)", r"336-\frac{1}{26}", r"n\le26\Delta",
                 r"410\Delta+12", r"417\Delta+39", r"a_V\to a_A",
                 r"2^{-n/27}", r"(n+1)\eta\ge9", r"n\le16\Delta",
                 r"336-\frac{1}{16}", r"2^{-n/24}", r"(n+1)\eta\ge5",
                 r"(335,336)", r"(504,503)", r"n\le22\Delta", r"3h\le 215n+2\Delta"):
        check(item in source, ("manuscript constant", item))

    # Table 1 consists of three tabular environments. Each body has one
    # printed row per line. A comma separates the entries in a parent tuple.
    table = source.split(r"\begin{table}", 1)[1].split(r"\end{table}", 1)[0]
    bodies = table.split(r"\midrule")[1:]
    check(len(bodies) == 3, "number of network tables")
    heads = {"Z": "b_{Z_i}", "I": "t_{s(i)}", "T": r"t_{\overline{s(i)}}"}
    expected = [
        [(i, OWNER[i], str(h), OBS[i]) for i, h in SIZE.items()],
        [(t, inputs, str(h)) for t, (h, inputs) in CORE.items()],
        [(t+"_i", inputs, heads[t]) for t, inputs in PATTERN.items()],
    ]
    for block, rows in zip(bodies, expected):
        body = block.split(r"\bottomrule", 1)[0]
        parsed = []
        for row in body.strip().split(r"\\"):
            if row.strip():
                parsed.append(tuple(" ".join(cell.strip().strip("$").replace(",", " ").split())
                                    for cell in row.split("&")))
        check(parsed == rows, ("network table", parsed, rows))


def graph():
    manuscript()
    arcs, cap, at, owners = {}, {}, {}, {}

    def add(a, b, h):
        check(a != b and (a, b) not in arcs and h > 0, (a, b, h))
        arcs[a, b] = h

    def port(name, s, h):
        at[name] = "v." + name
        cap[name], owners[name] = h, s
        add("source."+s, at[name], h)

    def wire(name, inputs, h, to=None):
        a = "a."+name
        for u in inputs.split():
            add(at[u], a, cap[u])
        cap[name] = h
        if to is None:
            at[name] = "b."+name
            add(a, at[name], h)
        else:
            add(a, "sink."+to, h)

    for i, h in SIZE.items():
        port(i, OWNER[i], h)
        port("E_"+i, OTHER[OWNER[i]], h)
    for t, (h, inputs) in CORE.items():
        wire(t, inputs, h)
    for i, h in SIZE.items():
        for t, parents in PATTERN.items():
            sink = {"I": OWNER[i], "T": OTHER[OWNER[i]]}.get(t)
            inputs = " ".join(OBS[i] if v == "O_i" else i if v == "i" else v[:-1]+i
                              for v in parents.split())
            wire(t+"_"+i, inputs, h, sink)
    extra = ("a.V", "a.A")
    check(extra not in arcs, "new edge")
    check(Counter(owners.values()) == {"L": 9, "R": 9}, "root slots")

    def audit(edges, augmented):
        vertices = {v for pair in edges for v in pair}
        inc = {v: set() for v in vertices}
        out = {v: set() for v in vertices}
        for u, v in edges:
            inc[v].add(u)
            out[u].add(v)
        check({u for u in vertices if not inc[u]} == {"source.L", "source.R"}, "roots")
        check({u for u in vertices if not out[u]} == {"sink.L", "sink.R"}, "sinks")
        for s in "LR":
            check(sum(edges["source."+s, v] for v in out["source."+s]) ==
                  sum(edges[v, "sink."+s] for v in inc["sink."+s]) == BUDGET[s], s)
        # Topological sort. Record all port words that can reach every vertex.
        depth, anc = {}, {}
        while len(depth) != len(vertices):
            ready = [v for v in vertices-depth.keys() if inc[v] <= depth.keys()]
            check(ready, "cycle")
            for v in ready:
                depth[v] = max((1+depth[u] for u in inc[v]), default=0)
                anc[v] = {v[2:]} if v.startswith("v.") else set().union(*(anc[u] for u in inc[v]))
        check((len(vertices), len(edges), max(depth.values())) ==
              (76, 160+augmented, 9+augmented), "DAG parameters")
        check(anc["a.V"] == set("XY") and anc["a.B"] == set("CY"), "selector")
        check(anc["a.A"] == (set("CXY") if augmented else set("CX")), "parents of A")
        for v in ("a.U", "a.W", "a.V"):
            check(set("XY") <= anc[v], ("can compute shift", v))
        check(owners["X"] != owners["Y"], "opposite roots")
        for i in SIZE:
            check(anc["b.Z_"+i] <= set(SIZE) | {"E_"+i}, ("guard", i))
            check(anc["a.I_"+i] <= set(SIZE) | {"E_"+i}, ("delivery", i))
            check(inc["a.T_"+i] == {"b.Z_"+i, "v."+i}, ("side i", i))
            check(inc["a.I_"+i] == {"b.Z_"+i, "v.E_"+i}, ("side E", i))
        for i in "CXY":
            check(anc["a.I_"+i] == set("CXY") | {"P_"+i, "E_"+i}, ("crossing", i))
            check(owners["P_"+i] == owners["E_"+i] == OTHER[owners[i]], "opposite pads")
        if not augmented:
            check(all(not set("XY") <= anc[v] for v in ("a.A", "a.B")), "no joint choice")
        check(len(out["b.A"]) == 4 and len(out["b.W"]) == 6, "index copies")
        for u, v in edges:
            if u in ("a.A", "a.W", "b.A", "b.W"):
                check(edges[u, v] >= 9, ("index space", u, v))
        for i in ("P_C", "P_X", "P_Y"):
            check("b.W" in inc["a.Z_"+i], ("index to terminal", i))
    audit(arcs, 0)
    # The numerical weight 9 here is the block charge. Topology only for this edge.
    audit({**arcs, extra: 9}, 1)
    print("Topology: 76 vertices, 160/161 edges, depths 9/10, cuts 168 and 168.")


def subsets(a):
    for mask in range(1, 1 << len(a)):
        yield tuple(x for j, x in enumerate(a) if mask >> j & 1)


def maps(domain):
    # Restricted growth strings give exactly one copy of each output partition.
    if not domain:
        yield {}
    else:
        for f in maps(domain[:-1]):
            for v in range(max(f.values(), default=-1)+2):
                yield {**f, domain[-1]: v}


def rectangles():
    pairs = list(product(range(2), repeat=2))
    images = list(subsets(pairs))
    def nonrect(S):
        return len(S) < len({x for x, _ in S}) * len({y for _, y in S})

    check(sum(map(nonrect, images)) == 6, "number of nonrectangles")
    control = Counter()
    two = Counter()
    # Group the right images by their Y projection and the slice at a fixed k.
    # Even nonmatching fibers are tested in the two-root experiment.
    weights = Counter()
    for R in images:
        ys = tuple(sorted({y for y, _ in R}))
        for k in sorted({k for _, k in R}):
            ys_k = tuple(sorted(y for y, z in R if z == k))
            weights[ys, ys_k, nonrect(R)] += 1

    for L in images:
        cs = tuple(sorted({c for c, _ in L}))
        xs = {x for _, x in L}
        for ys in ((0,), (1,), (0, 1)):
            triples = [(c, x, y) for c, x in L for y in ys]
            ab = list(product(maps(L), maps(list(product(cs, ys)))))
            if len(ys) == 2:
                control["all"] += len(ab)
            for A, B in ab:
                def key(r):
                    c, x, y = r
                    return A[c, x], B[c, y]
                decode = {key(t): t for t in triples}
                injective = len(decode) == len(triples)
                if len(ys) == 2 and injective:
                    control["primary"] += 1
                for S in subsets(triples):
                    used = {y for c, x, y in S}
                    wt = sum(count for (yy, kk, _), count in weights.items()
                             if yy == ys and used <= set(kk))
                    nw = sum(count for (yy, kk, nr), count in weights.items()
                             if yy == ys and used <= set(kk) and nr and nonrect(L))
                    # Conditional on k,w the original rows are uniform. Draw two
                    # independent rows given c, then take the first x and second y.
                    m = len(S)
                    C = Counter(c for c, x, y in S)
                    joint = Counter()
                    for c, x, y in S:
                        for d, u, v in S:
                            if c == d:
                                joint[c, x, v] += Q(1, m*C[c])
                    check(set(joint) <= set(triples) and sum(joint.values()) == 1, "support")
                    check(all(sum(q for t, q in joint.items() if t[0] == c) == Q(f, m)
                              for c, f in C.items()), "preserves c")
                    for j in (1, 2):
                        marg = Counter((r[0], r[j]) for r in S)
                        crossed_marg = Counter()
                        for r, q in joint.items():
                            crossed_marg[r[0], r[j]] += m*q
                        check(marg == crossed_marg, "conditional marginal")
                    # Test the ambiguity of C both before and after resampling.
                    def ambiguous(rows):
                        return len({(key(t), t[0]) for t in rows}) > len({key(t) for t in rows})
                    crossed = ambiguous(joint)
                    two["tested"] += wt
                    two["both_nonrect"] += nw
                    two["new_ambiguity"] += wt * int(crossed and not ambiguous(S))
                    if not injective:
                        continue
                    check(not crossed and all(decode[key(t)] == t for t in joint), "crossed AB")
                    two["injective"] += wt
                    match = all(len({r[:j]+r[j+1:] for r in S}) == m for j in range(3))
                    if len(ys) != 2 or not match:
                        continue
                    a = len({A[c, x] for c, x, y in S})
                    b = len({B[c, y] for c, x, y in S})
                    area = sum(t*t for t in C.values())
                    check(len(joint) == area, "matching area")
                    check(m*m <= len(C)*area <= len(C)*a*b, "area")
                    bound = 2*len(xs)*len(C)*a*b
                    check(m**3 <= bound, "control cube")
                    control["fibers"] += 1
                    control["nonrect"] += nonrect(L)
                    control["tight"] += m**3 == bound
                    control["new_rows"] += len(joint) > m
                    control["nr_new_rows"] += (len(joint) > m and nonrect(L))
    check(control == dict(all=661, primary=87, fibers=1262, nonrect=704,
                          tight=20, new_rows=330, nr_new_rows=144), "three-source sweep")
    check(two == dict(tested=679040, both_nonrect=97440, new_ambiguity=20160,
                      injective=55488), "two-source sweep")
    # Three-row example in Section 4. At k=w=0 the
    # original mass is uniform on three triples. Both port images are nonproducts.
    L = ((0, 0), (0, 1), (1, 0))
    R = ((0, 0), (1, 0), (1, 1))
    S = ((0, 0, 0), (0, 1, 1), (1, 0, 1))
    check(all((c, x) in L and (y, 0) in R for c, x, y in S), "legal witnesses")
    check(len({(x, y) for c, x, y in S}) == 3 and nonrect(L) and nonrect(R), "before crossing")
    hist = Counter(c for c, x, y in S)
    mass = Counter()
    for (c, x, _), (d, _, y) in product(S, repeat=2):
        if c == d and (x, y) == (0, 1):
            mass[c] += Q(1, 3*hist[c])
    check(mass == {0: Q(1, 6), 1: Q(1, 3)}, "new C ambiguity in cell 01")
    print("Three-source control", dict(control))
    print("Two binary port images, all maps and nonempty fixed-k fibers", dict(two))


def lift_test():
    # One side of Lemma 2 in isolation. m is a uniform bit. The opposite
    # root is uniform on six (y,q) ports. The decoder must get m from u,q,
    # where u is any partition of the eight (m,y) cells. Couplings can
    # change the ambiguity given u alone, even though m and y keep their laws.
    pad = ((0,), (1,), (0, 1), (0, 1))
    cells = list(product(range(2), range(4)))
    totals = [2*len(s) for s in pad]
    weights = [list(k)+[v-j for v, j in zip(totals, k)]
               for k in product(*(range(n+1) for n in totals)) if sum(k) == 6]

    def conditional_power(labels, w):
        # 2^(12 H(m | u)), including zero-probability cells.
        a, b = Counter(), Counter()
        for (m, y), mass in zip(cells, w):
            u = labels[m, y]
            a[u] += mass
            b[u, m] += mass
        val = Q(1)
        for v in a.values():
            val *= v**v
        for v in b.values():
            val /= v**v
        return val

    tested = valid = changed = 0
    maximum = 0
    for u in maps(cells):
        tested += 1
        decoded = {}
        if any(decoded.setdefault((u[m, y], q), m) != m
               for m, y in cells for q in pad[y]):
            continue
        valid += 1
        baseline = conditional_power(u, [len(pad[y]) for m, y in cells])
        for w in weights:
            val = conditional_power(u, w)
            check(val <= Q(8, 6)**12, "coupling bound")
            maximum = max(maximum, val)
            changed += val > baseline
    check((tested, valid, len(weights), changed, maximum) == (4140, 279, 37, 650, 16), "lift")
    print("Marginal-preserving lift: partitions, eligible, couplings, increases, max power",
          tested, valid, len(weights), changed, maximum)


def guard():
    # A one-bit guard with a direct wire to each sink for a companion bit.
    # Left gets d,I and right gets y,T. Allow any Z(x,d,y,e). Equality tests
    # use bit sets for the 16 inputs (x,d,y,e) in lexicographic order.
    rows = list(product((0, 1), repeat=4))
    allbits = (1 << len(rows))-1

    def bits(pred):
        return sum(1 << i for i, r in enumerate(rows) if pred(*r))

    x, d, y, e = [bits(lambda *r: r[j]) for j in range(4)]
    images = ((15, 15), (7, 15), (15, 7), (7, 7))
    domains = {img: bits(lambda a, b, u, v: (img[0] >> (2*a+b) & 1) and
                        (img[1] >> (2*u+v) & 1)) for img in images}
    left = [bits(lambda a, b, u, v: 2*a+b == j) for j in range(4)]
    right = [bits(lambda a, b, u, v: 2*u+v == j) for j in range(4)]

    def binary(a, b):
        # Values on (0,0) normalized to zero, unused labels allowed.
        regions = (b & ~a, a & ~b, a & b)
        return [sum(q for j, q in enumerate(regions) if s >> j & 1) for s in range(8)]

    def decodes(a, b, dom, groups):
        for cell in (dom & ~(a | b), dom & b & ~a, dom & a & ~b, dom & a & b):
            if cell:
                first = (cell & -cell).bit_length()-1
                if cell & ~groups[first//4 if groups is left else first % 4]:
                    return False
        return True

    def pow_entropy(*vv, dom):
        # 2^(m H) for the uniform distribution on dom. Exact rationals.
        hist = Counter(tuple((v >> j) & 1 for v in vv) for j in range(16) if dom >> j & 1)
        m = sum(hist.values())
        val = Q(m**m, 1)
        for k in hist.values():
            val /= k**k
        return val

    counts = Counter()
    masks = Counter()
    for z in range(0, 1 << 16, 2):
        ivals, tvals = binary(z, e), binary(z, x)
        for img, dom in domains.items():
            valid_i = sum(decodes(i, d, dom, left) for i in ivals)
            if not valid_i:
                continue
            valid_t = sum(decodes(y, t, dom, right) for t in tvals)
            if not valid_t:
                continue
            counts[img] += valid_t*valid_i
            masks[img] += 1
            m = bin(dom).count("1")
            slack = Q(16, m)**m
            check(pow_entropy(x, z, e, dom=dom) <=
                  pow_entropy(z, e, dom=dom)*slack, "guard conditional loss")
            if dom == allbits:
                check(z == x ^ e, "full binary guard")
    check(counts == masks == {(7, 7): 256, (7, 15): 16, (15, 7): 16, (15, 15): 1},
          "guard census with total truth tables, including unused rows")
    print("Guard sweep, normalized realizations", dict(counts), "surviving Z", dict(masks))


def shared_key():
    # The normalized table F(K,q1,q2) may use up to eight letters.
    # For each auxiliary, a residual observation is either K or constant.
    abc = list(product(range(2), repeat=3))
    trials = valid = tight = unequal = 0
    for f in maps(abc):
        if any(f[0, a, b] == f[1, a, b] for a, b in product(range(2), repeat=2)):
            continue
        for reveal in product((0, 1), repeat=2):
            trials += 1
            if not all(len({(f[t], t[3-j], t[0]*reveal[j-1], t[j]) for t in abc}) ==
                       len({(f[t], t[3-j], t[0]*reveal[j-1]) for t in abc}) for j in (1, 2)):
                continue
            valid += 1
            sizes = [2-r for r in reveal]
            count = len(set(f.values()))
            check(all(2*s <= count for s in sizes), "shared F")
            tight += count == 2*max(sizes) and max(sizes) == 2
            unequal += sizes[0] != sizes[1]
    check((trials, valid, tight, unequal) == (6628, 619, 22, 216), "shared key census")
    print("Shared key: trials, valid, tight nonsingleton, asymmetric", trials, valid, tight, unequal)


def field_checks():
    domain = range(8)

    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            a <<= 1
            if a & 8:
                a ^= 0b1011
            b >>= 1
        return v

    mm = [[mul(a, b) for b in domain] for a in domain]
    for a in domain:
        check(mm[1][a] == a and mm[0][a] == 0, "units")
        if a:
            check(sorted(mm[a]) == list(domain), "invertible")
    for a, b, c in product(domain, repeat=3):
        check(mm[a][b] == mm[b][a], "commutativity")
        check(mm[mm[a][b]][c] == mm[a][mm[b][c]], "associativity")
        check(mm[a][b ^ c] == mm[a][b] ^ mm[a][c], "distributivity")
    pairs = list(combinations(range(9), 2))
    pairs = [(a, b-1) for a, b in pairs]
    check(len(pairs) == 36 and 36**4 == 1679616 < 2**21, "pair budget")
    # A scalar version of the resampling example. Give each old (x,y)
    # four equally likely ways of drawing two endpoints with replacement.
    old, crossed = defaultdict(Counter), defaultdict(Counter)
    for a, b, x, y in product(domain, repeat=4):
        old[x, mm[a][x] ^ b, y, mm[a][y] ^ b][a, b] += 1
        w = min(x, y), max(x, y)
        for xp, yp in product((x, y), repeat=2):
            crossed[xp, mm[a][xp] ^ b, yp, mm[a][yp] ^ b, w][a, b] += 1
    for cells, expected in [(old, Q(1, 8)), (crossed, Q(9, 16))]:
        equal = total = 0
        for key, counts in cells.items():
            diagonal = key[0] == key[2]
            check(len(counts) == (8 if diagonal else 1), "line ambiguity")
            check(len(set(counts.values())) == 1, "uniform posterior on lines")
            total += sum(counts.values())
            if diagonal:
                equal += sum(counts.values())
        check(Q(equal, total) == expected, "equal abscissae")
    print("Scalar resampling: coincidence probabilities 1/8 and 9/16.")
    curves = defaultdict(lambda: defaultdict(list))
    count = 0
    for a, b, x, y in product(domain, repeat=4):
        u, v = mm[a][x] ^ b, mm[a][y] ^ b
        d, e = a ^ x ^ y, b ^ mm[x][y]
        curves[d, e][a, b].append((x, y))
        if x != y:
            aa = mm[x ^ y].index(u ^ v)
            check((aa, u ^ mm[aa][x]) == (a, b), "two-point interpolation")
        p, q = pairs[pairs.index((min(x, y), max(x, y)))]
        for k, l in product(domain, repeat=2):
            w, r = k ^ d, l ^ e
            dd, ee = w ^ k, r ^ l
            check((dd ^ x ^ y, ee ^ mm[x][y]) == (a, b), "secondary C")
            check((dd ^ a ^ y, dd ^ a ^ x) == (x, y), "secondary X,Y")
            for z, value in ((x, u), (y, v)):
                check((w ^ d, r ^ value ^ mm[z][z] ^ mm[d][z]) == (k, l), "key at a point")
            check((w ^ a ^ p ^ q, r ^ b ^ mm[p][q]) == (k, l), "key from multiset")
            count += 1
        for t in domain:
            orig = x ^ t
            check((d ^ a ^ y ^ t, d ^ a ^ (orig ^ t)) == (orig, y), "undo/apply shift")
            check((d ^ (orig ^ t) ^ y, e ^ mm[orig ^ t][y]) == (a, b), "shifted C")
    check(count == 8**6 and len(curves) == 64, "scalar cases")
    for curve in curves.values():
        check(Counter(map(len, curve.values())) == {1: 8, 2: 28}, "fiber sizes")
        cells = Counter()
        for (a, b), S in curve.items():
            for (x, _), (_, y) in product(S, repeat=2):
                cells[x, mm[a][x] ^ b, y, mm[a][y] ^ b] += 1
        check(sum(cells.values()) == 120 and len(cells) == 64, "crossed area")
        check(Counter(cells.values()) == {1: 56, 8: 8}, "cell multiplicities")

    # Independent masks, applied to equal-length binary strings.
    for i, p, q, e in product(range(2), repeat=4):
        f = i ^ p ^ q
        check((f ^ p ^ q, f ^ i ^ q, f ^ i ^ p) == (i, p, q), "F masks")
        z = i ^ e
        check((z ^ e, z ^ i) == (i, e), "guard XORs")

    # n=1. The two syndrome bits are the low two bits of the first slope.
    # Good differences have no zero. All 4096 differences admit a constant shift.
    vec = list(product(domain, repeat=4))
    for diff in vec:
        t = next(j for j in domain if j not in diff)
        check(all(z ^ t for z in diff), "small cover")
    for t in domain:
        check(not all(z ^ t for z in [t]*4), "blind shift fails")
    check(sum((a[0] & 3) == 0 for a in vec) == 1024, "X=Y=0 ambiguity")
    print("Field:", count, "inputs, all 64 curves have 120 crosses in 64 cells, 1024 slopes.")
    nonlinear(mm)


def nonlinear(mm):
    # Nonlinear attempt at n=1. Reindex X pointwise by u -> u^3 + 1.
    # Use all the actual sink slots, not only the primary observation.
    phi = [mm[mm[u][u]][u] ^ 1 for u in range(8)]
    check(sorted(phi) == list(range(8)) and phi[:2] == [1, 0], "cubic permutation")
    check(any(phi[i ^ j] ^ phi[0] != phi[i] ^ phi[j] for i, j in product(range(8), repeat=2)),
          "genuinely nonlinear")
    # Pack four field elements in a 12-bit word. C and K are low/high halves.
    def pack(chars):
        return sum(x << (3*j) for j, x in enumerate(chars))

    def unpack(z):
        return [(z >> (3*j)) & 7 for j in range(4)]

    def pair(a, b):
        return a | b << 12

    def multiply(a, b):
        return pack(mm[u][v] for u, v in zip(unpack(a), unpack(b)))

    def run(slope, raw_point, shifted):
        r = dict.fromkeys(SIZE, 0)
        r.update(C=slope, X=pack([raw_point]*4))
        E = dict.fromkeys(SIZE, 0)
        E["P_C"] = slope
        src = {s: tuple([r[i] for i in SIZE if OWNER[i] == s] +
                        [E[i] for i in SIZE if OWNER[i] != s]) for s in "LR"}
        xp = pack(phi[u] for u in unpack(r["X"]))
        y = r["Y"]
        offset = 0
        if shifted:
            j = next(t for t in range(8) if t not in unpack(xp ^ y))
            offset = pack([j]*4)
        x = xp ^ offset
        u, v = multiply(slope, x), multiply(slope, y)
        # The intercept is zero in these tests.
        A, B = (x, u, slope & 3), (y, v)
        d = slope ^ x ^ y
        W = r["K"] ^ pair(d, multiply(x, y))
        U = d
        V = [sorted(t) for t in zip(unpack(x), unpack(y))]
        l, rr = (pack(t[j] for t in V) for j in (0, 1))
        # The tested vectors are either entirely distinct or identical zero points.
        if x == y == 0:
            ah = A[2]  # all other erased bits default to zero
        else:
            check(all(unpack(x ^ y)), "test erasures")
            ah = pack(mm[t].index(value) for t, value in zip(unpack(x ^ y), unpack(u ^ v)))
        ch = pair(ah, u ^ multiply(ah, x))
        xh = pack(phi.index(a) for a in unpack(x ^ offset))
        ka = W ^ pair(U, u ^ multiply(x, x) ^ multiply(U, x))
        kb = W ^ pair(U, v ^ multiply(y, y) ^ multiply(U, y))
        kc = W ^ r["C"] ^ pair(l ^ rr, multiply(l, rr))
        curve = W ^ r["K"]
        sc = curve ^ pair(x ^ y, multiply(x, y))
        sx = pack(phi.index(t) for t in unpack((curve & 4095) ^ slope ^ y ^ offset))
        sy = (curve & 4095) ^ slope ^ x
        # All five original auxiliaries are zero on these two witnesses.
        est = dict(C=ch, X=xh, Y=y, K=ka, P_C=ch ^ sc, P_X=xh ^ sx,
                   P_Y=y ^ sy, Q_B=ka ^ kb, Q_C=ka ^ kc)
        dest = {"L": [], "R": []}
        for i in SIZE:
            z = est[i] ^ E[i]
            dest[OWNER[i]].append(z ^ E[i])
            dest[OTHER[OWNER[i]]].append(z ^ r[i])
            if shifted or raw_point == 0:
                check((z ^ E[i], z ^ r[i]) == (r[i], E[i]), "repaired")
        return src, dest, (A, B)

    for a in (0, 4):
        run(a, 0, False)
        run(a, 1, True)
    left, right = (run(a, 1, False) for a in (0, 4))
    check(left[0]["L"] != right[0]["L"] and left[0]["R"] == right[0]["R"], "different inputs")
    check(left[2] == right[2] and left[1]["L"] == right[1]["L"], "entire left sink collision")
    print("Nonlinear control: the cubic map exchanges 0 and 1, moving the collision when Y is zero.")


def bounds():
    rho = Q(17, 16)**12 * Q(4, 9)
    check(rho**9 < Q(1, 2) and 2*17**108*4**9 < 16**108*9**9, "decay")
    check(2**9 == 512 > 27*12, "translation union bound")
    for n in (1, 2, 3, 4, 9, 27, 54):
        moment = Q()
        for j in range(4*n+1):
            failure = min(1, Q(2**(3*j), 2**(2*n)))
            check(failure**3 <= Q(3, 2)**(3*j-2*n), "power bound")
            moment += comb(4*n, j)*7**(4*n-j)*failure
        check((moment/8**(4*n))**3 <= rho**n, "average")
    cap = sum(CORE[t][0] for t in "ABUUVWWW")
    check((cap, cap+24+12, 3*36+2*12+3*24) == (167, 203, 204), "three-source bound")
    check(2*sum(SIZE[i] for i in "CXY") + 3*SIZE["K"] == cap+1, "margin")
    check(sum(BUDGET.values()) == 2*sum(SIZE.values()) == 336, "total")
    # Coefficients in units of the common deficit. Use the same h on both
    # sides of the mask. Each secondary loss uses exactly two guard estimates.
    guard_loss = 1  # two opposite cut deficits sum to one common deficit
    secondary_loss = 1+2*guard_loss
    primary_k = guard_loss+1
    # In the crossed observation the two coupled projections each cost one.
    fixed_loss = 2 + 5*(secondary_loss-1) + (primary_k-1)
    coarse = 3 + fixed_loss + 6
    check(coarse == 22 <= 26, "coarse converse")
    # Each group comprises the masks, the core's private port and all
    # private ports for the masks. Each noncore port must occur just once.
    groups = dict(C=["P_C"], X=["P_X"], Y=["P_Y"], K=["Q_B", "Q_C"])
    port_groups = {i: ps+["E_"+j for j in [i]+ps] for i, ps in groups.items()}
    check(Counter(p for group in port_groups.values() for p in group) ==
          Counter([p for p in SIZE if p not in groups]+["E_"+p for p in SIZE]),
          "disjoint noncore groups")
    charges = {i: len(ps)+(i == "K") for i, ps in groups.items()}
    check(list(charges.values()) == [1, 1, 1, 3], "residual deficit coefficients")
    check((3*72-(cap+24+24), fixed_loss, max(charges.values())) == (1, 13, 3),
          "joint entropy gap")
    check(3 == max(charges.values()) and fixed_loss + max(charges.values()) == 16,
          "cancellation of the core deficit")
    check(Q(21, 20)**96 * Q(5, 7)**16 < Q(1, 2), "optimized exponent")
    # Exact product bound for all eight class sizes summing to 4n.
    check(3*(3*4-8*2) == -12 and 8*3 <= 2**5, "indexed matrices")
    for z in product(range(8), repeat=4):
        sizes = [z.count(a) for a in range(8)]
        failure = Q(1)
        for size in sizes:
            failure *= Q(2**(3*size)-1, 4)**3
        check(sum(sizes) == 4 and failure < Q(1, 4096), "partition at length one")
    check(2 + 24*(5*secondary_loss + primary_k) == 410, "literal lists")
    check(3*72 == 216 and cap + 24 + 24 == 215, "list margin")
    check((3+3*2+24*(5*secondary_loss+primary_k), 3+3*12) == (417, 39), "list proof")
    print("Coordination: 24 choices in five bits, moment exponent above 1/24.")
    print("Budgets: control 203 < 204, margin 168 - 167, gaps 1/26, 1/22 and 1/16.")


def identities():
    """Expand chain-rule identities as integer combinations of formal H(subset).
    This does not infer independence, functional dependencies or nonnegativity.
    """
    def h(a, c=""):
        return [(1, frozenset(a+c)), (-1, frozenset(c))]

    def neg(x):
        return [(-s, v) for s, v in x]

    def mi(a, b, c=""):
        return h(a, c)+neg(h(a, b+c))

    def same(left, right, name):
        terms = Counter()
        for s, v in left+neg(right):
            if v:
                terms[v] += s
        check(not any(terms.values()), (name, terms))

    # Symbols local to each identity. L owns x and R owns E.
    same(mi("T", "R"), mi("T", "E")+mi("T", "R", "E")+neg(mi("T", "E", "R")),
         "split opposite information")
    same(mi("T", "R", "E")+mi("L", "R", "TE"),
         mi("L", "R", "E")+mi("T", "R", "LE"), "independence step")
    same(mi("Z", "L", "E")+h("Z", "LE")+mi("E", "Zx"),
         h("Z", "x")+mi("Z", "x", "E")+mi("x", "E"), "two cuts")
    same(h("x", "ZE"), h("x", "E")+neg(mi("Z", "x", "E")), "conditional loss")
    # Secondary observation z, masks ab, common F, tested pad p and siblings s.
    same(h("i", "z")+h("psab", "iz"),
         h("sab", "z")+h("F", "zsab")+h("p", "Fzsab")+h("i", "Fzsabp")+
         neg(h("F", "izpsab")), "shared list")
    same(h("m", "AB"), h("m", "ABq")+mi("m", "q", "AB"), "lift")
    same(mi("q", "myAB"), mi("q", "AB")+mi("q", "m", "AB")+mi("q", "y", "ABm"),
         "lift information")
    # Conditional crossing, followed by an identity on the original law.
    same(h("AB", "WK"), h("C", "WK")+h("A", "CWK")+h("B", "CWK")+
         neg(mi("A", "B", "CWK"))+neg(h("C", "ABWK")), "resampled pair")
    # T denotes the pair (W,K). On the resampled law we use conditional
    # independence. On the original law W is determined by C,X,Y,K.
    same(h("CXT")+h("CYT")+neg(h("CT")), h("CXYT")+mi("X", "Y", "CT"),
         "joint resampling")
    same(h("AT")+h("BT")+neg(h("T")), h("ABT")+mi("A", "B", "T"), "two views")
    same(h("CXYT"), h("ABT")+h("CXY", "ABT")+neg(h("AB", "CXYT")), "decoding")
    for i in "CXY":
        rest = "CXY".replace(i, "")+"WK"
        same(h("CXYK")+h("W", "CXYK"), h(rest)+h(i, rest), "core slice")
    same(h("WPK")+h("Z", "WPK"), h("WPZ")+h("K", "WPZ"), "key estimate")
    same(h("MD")+h("E", "MD"), h("M")+h("DE", "M"), "port complement")
    print("Formal entropy identities: integer coefficient checks passed.")


def binary_inner_bound():
    """Check the C and K rows of the four-source binary construction, over GF(2)."""
    def rank(rows):
        basis = {}
        for r in rows:
            while r:
                pivot = r.bit_length()
                if pivot not in basis:
                    basis[pivot] = r
                    break
                r ^= basis[pivot]
        return len(basis)

    def add(a, b):
        check(len(a) == len(b), "binary sum")
        return [u ^ v for u, v in zip(a, b)]

    for n, z, p, h, ell, short in [(2, 5, 18, 6, 5, 0), (3, 8, 28, 8, 7, 1)]:
        bits = iter(1 << i for i in range(72*n-1))

        def take(k):
            return [next(bits) for _ in range(k)]

        Z, P, Qpart, H = take(z), take(p), take(p), take(h)
        XP, XH, YQ, YH, K = take(p), take(h), take(p), take(h), take(24*n-short)
        C, X, Y = Z+P+Qpart+H, XP+XH, YQ+YH
        check(next(bits, None) is None, "binary dimension")
        L, R, J = add(P, XP), add(Qpart, YQ), add(H, add(XH, YH))
        A = X+P+Z[short:]+H[:ell]
        B = Y+Qpart+Z[:short]+Z[2*short:]+H[ell:]
        V, U = XP+YQ+add(XH, YH)[short:], J+add(L, R)
        if short:
            W = [Z[0] ^ Z[1] ^ J[0]] + add(K, Z+L+R+J[1:])
        else:
            W = add(K, Z+L+R+J+[0])
        for name, word in zip("ABUVW", (A, B, U, V, W)):
            check(len(word) == CORE[name][0]*n, (name, n))
        for obs, demand in [(A+B, C+X+Y), (W+X+Y+K, C), (W+C+Y+K, X),
                            (W+C+X+K, Y), (W+A+U, K), (W+B+U, K), (W+C+V, K)]:
            check(rank(obs) == rank(obs+demand), ("binary recovery", n))
        data = dict(C=C, X=X, Y=Y, K=K)
        lengths = {s: BUDGET[s]*n for s in BUDGET}
        for label, word in data.items():
            missing = SIZE[label]*n-len(word)
            check(missing == int(label == ("K" if short else "C")), label)
            lengths[OWNER[label]] -= missing
        check((lengths["L"], lengths["R"]) == ((335, 336) if n == 2 else (504, 503)),
              "two-unicast binary rates")
    print("Binary inner bound: seven recovery tests at each of lengths two and three.")


if __name__ == "__main__":
    graph()
    rectangles()
    lift_test()
    guard()
    shared_key()
    field_checks()
    binary_inner_bound()
    identities()
    bounds()
    print("PASS")

