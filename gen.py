"""Build R4Le15.lean from R4Le15.template.lean by filling in the certificate numbers:
26 orbit representatives, one witness shift vector per (representative, change of variables), and for every one of
the 6561 normalised functions which representative and change produce it.

This script only PROPOSES numbers. Lean's kernel checks every one of them; a wrong number makes the build fail.
usage: python -I -B gen.py [--out FILE.lean]"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PTS = [(a, b) for a in range(3) for b in range(3)]      # index of (z1, z2) is 3*z1 + z2
GA = [2, 1, 2, 2, 2, 1, 1, 0, 2]
GB = [1, 2, 1, 1, 0, 1, 1, 1, 0]
GBETA = [[], [2], [0, 1], [0, 0, 1], [1, 0, 1, 1], [1, 0, 2, 0, 0], [2, 0, 1, 0, 1, 1], [0, 1, 0, 0, 2, 2, 1],
         [0, 1, 2, 1, 2, 1, 2, 0]]
GL = [0, 0, 1, 1, 0, 2, 2, 1, 1]


def dig(n, k):
    return n // 3 ** k % 3


def valid(n):
    return (dig(n, 0) * dig(n, 3) + 2 * dig(n, 1) * dig(n, 2)) % 3 == 1 and dig(n, 4) != 0


TR = [n for n in range(2187) if valid(n)]


def code(values):
    return sum(v * 3 ** k for k, v in enumerate(values))


def act(n, r):
    a, b, c, d, s, m1, m2 = [dig(n, k) for k in range(7)]
    out = []
    for z1, z2 in PTS:
        y1 = (a * z1 + b * z2) % 3
        y2 = (c * z1 + d * z2) % 3
        out.append(s * (dig(r, 3 * y1 + y2) + 2 * dig(r, 0) + 2 * (m1 * y1 + m2 * y2)) % 3)
    return code(out)


def tmpl(w):
    vals = []
    for z1, z2 in PTS:
        hs = []
        for j in range(9):
            u = dig(w, j) + GA[j] * z1 + GB[j] * z2 + sum(x * y for x, y in zip(GBETA[j], hs))
            hs.append(u * u % 3)
        vals.append(sum(x * y for x, y in zip(GL, hs)) % 3)
    return code([(v + 2 * vals[0]) % 3 for v in vals])


image = {}
for w in range(3 ** 9):
    image.setdefault(tmpl(w), w)
assert len(image) == 6036, len(image)

covered, reps = {}, []
for m in range(6561):
    g = 3 * m                                            # normalised functions: value 0 at the origin
    if g in covered:
        continue
    i = len(reps)
    reps.append(g)
    for n in TR:
        covered.setdefault(act(n, g), (i, n))
assert len(covered) == 6561

wit, misses = [], []
for r in reps:
    word, bad = 0, 0
    for j, n in enumerate(TR):
        w = image.get(act(n, r))
        bad += w is None
        word |= (0 if w is None else w) << (15 * j)
    wit.append(word)
    misses.append(bad)

orb = []
for block in range(27):
    word = 0
    for j in range(243):
        i, n = covered[3 * (243 * block + j)]
        word |= (i * 2187 + n) << (16 * j)
    orb.append(word)


# inverse of the 9x9 matrix of the nine basis functions of the two first variables
def basis(x, y):
    s0, s1 = x * x % 3, y * y % 3
    return [1, x, y, s0, s1, (x + y) ** 2 % 3, (s0 + y) ** 2 % 3, (x + s1) ** 2 % 3, (s0 + s1) ** 2 % 3]


B = [basis(*p) for p in PTS]                             # row = point, column = basis function
A = [B[i] + [int(i == k) for k in range(9)] for i in range(9)]
for col in range(9):
    piv = next(r for r in range(col, 9) if A[r][col])
    A[col], A[piv] = A[piv], A[col]
    A[col] = [v * A[col][col] % 3 for v in A[col]]
    for r in range(9):
        if r != col and A[r][col]:
            A[r] = [(v - A[r][col] * p) % 3 for v, p in zip(A[r], A[col])]
MINV = [row[9:] for row in A]                            # coefficient m of h = sum_p MINV[m][p] h(p)

data = [
    "def repCodes : List ℕ := %s" % reps,
    "def witData : List ℕ := [%s]" % ",\n  ".join(hex(x) for x in wit),
    "def orbData : List ℕ := [%s]" % ",\n  ".join(hex(x) for x in orb),
    "def minv : List (List ℕ) := %s" % MINV,
]
checks = ["theorem rep_check_%d : (fails (reps %d) trCodes (witData.getD %d 0)).length ≤ 45 := by\n"
          "  decide +kernel  -- big" % (i, i, i) for i in range(len(reps))]
combined = ["/-- every representative has at most 45 bad changes of variables -/",
            "theorem rep_check (i : ℕ) (hi : i < %d) : (fails (reps i) trCodes (witData.getD i 0)).length ≤ 45 :=" % len(reps),
            "  match i, hi with"]
combined += ["  | %d, _ => rep_check_%d" % (i, i) for i in range(len(reps))]
combined += ["  | n + %d, h => absurd h (by omega)" % len(reps)]
text = open(os.path.join(HERE, "R4Le15.template.lean"), encoding="utf-8").read()
assert text.count("--@@DATA@@") == 1 and text.count("--@@REPCHECKS@@") == 1
text = text.replace("--@@REPCHECKS@@", "\n\n".join(checks) + "\n\n" + "\n".join(combined))
out = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else os.path.join(HERE, "R4Le15.lean")
with open(out, "w", encoding="utf-8", newline="\n") as fh:
    fh.write(text.replace("--@@DATA@@", "\n\n".join(data)))
print("representatives", len(reps), "| worst number of bad changes", max(misses), "| changes", len(TR),
      "| template reaches", len(image), "of 6561")
