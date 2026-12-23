# R(4) <= 15, proved in Lean 4

Made 2026-12-22 by Claude Code (lab work, LAB Eden). Not reviewed by a person.

## What the theorem says

Every function from F3^4 to F3 can be computed with at most 15 squarings. Adding, scaling and constants are free.

```lean
theorem R4_le_15 (f : (Fin 4 -> V) -> V) :
    ∃ p : Program, p.squares.length ≤ 15 ∧ ∀ x, p.eval x = f x
```

`V` is `ZMod 3`. `Gate`, `Program`, `run` and `eval` are in the section "The computing model"
(lines 29 to 52 of `R4Le15.lean`). Those lines and the statement are what a reader has to check.
Everything else is Lean's job.

## How the proof works

1. Six squares of x0 and x1, together with 1, x0 and x1, give a basis for every function of (x0, x1).
   After these six squares, any function of (x0, x1) is free.
2. A fixed template of 9 squares in x2 and x3 has 9 constants. By choosing them it produces 6036 of
   the 6561 normalised functions of two variables (normalised: value 0 at the origin).
3. Each of the nine values of (x0, x1) leaves a different function of (x2, x3). The template's
   constants may depend on (x0, x1), by step 1. What must be the same for all nine is the adjustment:
   a determinant-1 change of (x2, x3), a sign and a linear term, 432 choices. Each of the nine cases
   rules out at most 45 of them, and 9 x 45 = 405 < 432, so one choice works for all. 6 + 9 = 15.

The construction is the one in the lab Matrix A7 compiler (`lanes/cert/vendor/r14/verify.py`).

## Files

| File | What it is |
|---|---|
| `R4Le15.lean` | the whole proof (generated; do not edit by hand) |
| `R4Le15.template.lean` | the proof without its number tables |
| `gen.py` | computes the tables. It only proposes numbers; the Lean kernel checks every one |
| `check.py` | runs Lean on the proof |

## How to run

Needs Python 3, the Lean 4.36.0-rc1 toolchain and a Lake project with a built Mathlib for that toolchain.
About 2 to 4 minutes and 4 GB of memory. `check.py` reads two environment variables and stops with a message
if one is not set:

- `R4_LAKE_PACKAGES`: the `.lake/packages` folder of the Lake project that holds the built Mathlib packages
- `R4_LEAN`: the full path of `lean.exe` of the 4.36.0-rc1 toolchain

```powershell
$env:R4_LAKE_PACKAGES = "<your Lake project>\.lake\packages"
$env:R4_LEAN = "<your toolchain folder>\bin\lean.exe"
py -3.12 check.py
```

## Checks run on 2026-12-22

File checked: `R4Le15.lean`, sha256 `c7d2a88cad21c338338879d455794cd9e6622481a3b031a013425e0bce3f7bf9`.

| Check | Result |
|---|---|
| Lean kernel (`check.py`) | accepted; axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Lab Matrix A7, throw-away copy, test key | `KERNEL_ACCEPTED`, 284 declarations |
| Copy of the proof with 3 deliberate errors (in Lean and in A7) | rejected, 3 errors |
| One byte of the pinned proof changed in the A7 copy | A7 would not start |
| One journal row edited in the A7 copy | A7 would not open the journal |

The real lab A7 was not changed: it does not have this target.

## What this is not

- Not a new bound. R(4) <= 15 was already claimed by Python checks. This is a Lean kernel proof of it.
- R(4) is still somewhere from 10 to 15. The lower bound 10 is not in this file. R(4) <= 14 is open.
- Not the 3,622-line `R4Le15.lean` named in the Gemini pack. That file was not found on this PC.
