/-
R(4) ≤ 15.

Every function F3^4 → F3 is computed by a straight-line program over F3 whose only nonlinear step is squaring,
with at most 15 squarings. Affine combinations (adding, scaling, constants) are free.

Construction: 6 squares of x0, x1 give a basis for all functions of (x0, x1); a fixed 9-square template in the
other two variables reaches 6036 of the 6561 normalised functions; one linear change of (x2, x3) works for all
nine slices at once (union bound: at most 45 bad changes per slice out of 432, and 9 · 45 < 432).

All finite facts are checked by Lean's kernel (`decide +kernel`). No `native_decide`, no `sorry`, no new axiom.
The certificate numbers come from `gen.py`, which only proposes them.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases


namespace PrimeAtta

open Finset

abbrev V := ZMod 3
abbrev Pt := V × V

/-! ## The computing model (read these definitions to know what the theorem says) -/

/-- One squaring step: weights on the four inputs, weights on the earlier squares (in order), a constant. -/
structure Gate where
  inp : Fin 4 → V
  prev : List V
  const : V

/-- A program: the list of squaring steps, and an affine output (not squared). -/
structure Program where
  squares : List Gate
  out : Gate

def dot (a b : List V) : V := (List.zipWith (· * ·) a b).sum

/-- The affine combination a gate takes of the inputs `x` and the earlier squares `vals`. -/
def lin (x : Fin 4 → V) (vals : List V) (g : Gate) : V :=
  (∑ i, g.inp i * x i) + dot g.prev vals + g.const

def run (x : Fin 4 → V) : List Gate → List V → List V
  | [], vals => vals
  | g :: gs, vals => run x gs (vals ++ [lin x vals g ^ 2])

def Program.eval (p : Program) (x : Fin 4 → V) : V := lin x (run x p.squares []) p.out

/-! ## The 9-square template -/

def gA (j : ℕ) : ℕ := [2,1,2,2,2,1,1,0,2].getD j 0
def gB (j : ℕ) : ℕ := [1,2,1,1,0,1,1,1,0].getD j 0
def gBeta (j : ℕ) : List ℕ :=
  [[],[2],[0,1],[0,0,1],[1,0,1,1],[1,0,2,0,0],[2,0,1,0,1,1],[0,1,0,0,2,2,1],[0,1,2,1,2,1,2,0]].getD j []
def gL : List ℕ := [0,0,1,1,0,2,2,1,1]

def step (c : ℕ → V) (z : Pt) (hs : List V) (j : ℕ) : List V :=
  hs ++ [(c j + (gA j : V) * z.1 + (gB j : V) * z.2 + dot ((gBeta j).map Nat.cast) hs) ^ 2]
def tvals (c : ℕ → V) (z : Pt) : List V := (List.range 9).foldl (step c z) []
/-- the template output with shift vector `c` -/
def T (c : ℕ → V) (z : Pt) : V := dot (gL.map Nat.cast) (tvals c z)

/-! ## The changes of variables -/

structure Tr where
  a : V
  b : V
  c : V
  d : V
  s : V
  m1 : V
  m2 : V
deriving DecidableEq

def Tr.valid (t : Tr) : Prop := t.a * t.d - t.b * t.c = 1 ∧ t.s ≠ 0

def act (t : Tr) (g : Pt → V) : Pt → V := fun z =>
  t.s * (g (t.a * z.1 + t.b * z.2, t.c * z.1 + t.d * z.2) - g (0, 0)
    - (t.m1 * (t.a * z.1 + t.b * z.2) + t.m2 * (t.c * z.1 + t.d * z.2)))

def comp (t s : Tr) : Tr :=
  ⟨s.a * t.a + s.b * t.c, s.a * t.b + s.b * t.d, s.c * t.a + s.d * t.c, s.c * t.b + s.d * t.d, t.s * s.s,
    s.m1 + s.s * (s.d * t.m1 - s.c * t.m2), s.m2 + s.s * (s.a * t.m2 - s.b * t.m1)⟩

def uncomp (s u : Tr) : Tr :=
  ⟨s.d * u.a - s.b * u.c, s.d * u.b - s.b * u.d, s.a * u.c - s.c * u.a, s.a * u.d - s.c * u.b, u.s * s.s,
    s.s * (s.a * (u.m1 - s.m1) + s.c * (u.m2 - s.m2)), s.s * (s.b * (u.m1 - s.m1) + s.d * (u.m2 - s.m2))⟩

/-- the template can produce `act t g` (after normalising its value at 0) -/
def Good (t : Tr) (g : Pt → V) : Prop := ∃ c : ℕ → V, ∀ z, T c z - T c (0, 0) = act t g z

/-! ## The same things on plain natural numbers, so the kernel can compute them

A shift vector, a change of variables and a function on the 9 points are each stored as one number in base 3. -/

def dig (n k : ℕ) : ℕ := n / 3 ^ k % 3
def sq3 (u : ℕ) : ℕ := u * u % 3

/-- the template as a loop over the gate tables (used to prove it is the template above) -/
def stepN (w z1 z2 : ℕ) (hs : List ℕ) (j : ℕ) : List ℕ :=
  hs ++ [sq3 (dig w j + gA j * z1 + gB j * z2 + (List.zipWith (· * ·) (gBeta j) hs).sum)]
def TNloop (w z1 z2 : ℕ) : ℕ :=
  (List.zipWith (· * ·) gL ((List.range 9).foldl (stepN w z1 z2) [])).sum % 3

/-- the same template written out gate by gate, which the kernel computes much faster (`TN_eq` proves them equal) -/
def TN (w z1 z2 : ℕ) : ℕ :=
  let h0 := sq3 (dig w 0 + 2 * z1 + 1 * z2 + 0)
  let h1 := sq3 (dig w 1 + 1 * z1 + 2 * z2 + (2 * h0 + 0))
  let h2 := sq3 (dig w 2 + 2 * z1 + 1 * z2 + (0 * h0 + (1 * h1 + 0)))
  let h3 := sq3 (dig w 3 + 2 * z1 + 1 * z2 + (0 * h0 + (0 * h1 + (1 * h2 + 0))))
  let h4 := sq3 (dig w 4 + 2 * z1 + 0 * z2 + (1 * h0 + (0 * h1 + (1 * h2 + (1 * h3 + 0)))))
  let h5 := sq3 (dig w 5 + 1 * z1 + 1 * z2 + (1 * h0 + (0 * h1 + (2 * h2 + (0 * h3 + (0 * h4 + 0))))))
  let h6 := sq3 (dig w 6 + 1 * z1 + 1 * z2 + (2 * h0 + (0 * h1 + (1 * h2 + (0 * h3 + (1 * h4 + (1 * h5 + 0)))))))
  let h7 := sq3 (dig w 7 + 0 * z1 + 1 * z2 + (0 * h0 + (1 * h1 + (0 * h2 + (0 * h3 + (2 * h4 + (2 * h5 +
    (1 * h6 + 0))))))))
  let h8 := sq3 (dig w 8 + 2 * z1 + 0 * z2 + (0 * h0 + (1 * h1 + (2 * h2 + (1 * h3 + (2 * h4 + (1 * h5 +
    (2 * h6 + (0 * h7 + 0)))))))))
  (0 * h0 + (0 * h1 + (1 * h2 + (1 * h3 + (0 * h4 + (2 * h5 + (2 * h6 + (1 * h7 + (1 * h8 + 0))))))))) % 3

/-- nine values (point `(z1,z2)` is digit `3*z1+z2`) packed into one number -/
def enc9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : ℕ :=
  a0 + 3 * a1 + 9 * a2 + 27 * a3 + 81 * a4 + 243 * a5 + 729 * a6 + 2187 * a7 + 6561 * a8

def tv (w z1 z2 : ℕ) : ℕ := (TN w z1 z2 + 2 * TN w 0 0) % 3
def tmplC (w : ℕ) : ℕ :=
  enc9 (tv w 0 0) (tv w 0 1) (tv w 0 2) (tv w 1 0) (tv w 1 1) (tv w 1 2) (tv w 2 0) (tv w 2 1) (tv w 2 2)

def av2 (n r y1 y2 : ℕ) : ℕ :=
  dig n 4 * (dig r (3 * y1 + y2) + 2 * dig r 0 + 2 * (dig n 5 * y1 + dig n 6 * y2)) % 3
def av (n r z1 z2 : ℕ) : ℕ :=
  av2 n r ((dig n 0 * z1 + dig n 1 * z2) % 3) ((dig n 2 * z1 + dig n 3 * z2) % 3)
def actC (n r : ℕ) : ℕ :=
  enc9 (av n r 0 0) (av n r 0 1) (av n r 0 2) (av n r 1 0) (av n r 1 1) (av n r 1 2) (av n r 2 0) (av n r 2 1)
    (av n r 2 2)

def validN (n : ℕ) : Bool := (dig n 0 * dig n 3 + 2 * (dig n 1 * dig n 2)) % 3 == 1 && dig n 4 != 0
def trCodes : List ℕ := (List.range 2187).filter validN

--@@DATA@@

def reps (i : ℕ) : ℕ := repCodes.getD i 0

/-- the changes of variables for which the stored shift vector does NOT work -/
def fails (r : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | n :: ns, data =>
    if (tmplC (data % 32768) == actC n r) = true then fails r ns (data / 32768)
    else n :: fails r ns (data / 32768)

/-- `k` functions starting at number `m`: each entry says which representative and change produce that function -/
def orbOK : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, m, data =>
    (decide (data % 65536 / 2187 < 26) && validN (data % 65536 % 2187)
      && (actC (data % 65536 % 2187) (reps (data % 65536 / 2187)) == 3 * m))
    && orbOK k (m + 1) (data / 65536)

/-! ## The two finite checks, run by the kernel

`gen.py` writes one theorem per representative, so the kernel frees its memory between them. -/

--@@REPCHECKS@@

/-- the 26 representatives cover all 6561 normalised functions -/
theorem orbit_check :
    (List.range 27).all (fun b => orbOK 243 (243 * b) (orbData.getD b 0)) = true := by
  decide +kernel  -- big

/-! ## From the computations back to mathematics -/

def idx (z : Pt) : ℕ := 3 * z.1.val + z.2.val
def fnOf (r : ℕ) : Pt → V := fun z => (dig r (idx z) : ℕ)
def tr (n : ℕ) : Tr := ⟨dig n 0, dig n 1, dig n 2, dig n 3, dig n 4, dig n 5, dig n 6⟩

lemma two_eq_neg_one : (2 : V) = -1 := by decide

lemma dig_enc9 (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b < 3) (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    dig (enc9 (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2) (f 2 0) (f 2 1) (f 2 2)) (3 * a + b) = f a b := by
  have h0 := hf 0 0
  have h1 := hf 0 1
  have h2 := hf 0 2
  have h3 := hf 1 0
  have h4 := hf 1 1
  have h5 := hf 1 2
  have h6 := hf 2 0
  have h7 := hf 2 1
  have h8 := hf 2 2
  have ca : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have cb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ca with rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl <;> unfold dig enc9 <;> norm_num <;> omega

lemma dot_cast (a b : List ℕ) :
    dot (a.map Nat.cast) (b.map Nat.cast) = (((List.zipWith (· * ·) a b).sum : ℕ) : V) := by
  induction a generalizing b with
  | nil => simp [dot]
  | cons x xs ih =>
    cases b with
    | nil => simp [dot]
    | cons y ys =>
      have := ih ys
      simp only [dot] at this
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, this]

lemma fold_cast (w : ℕ) (z : Pt) (js : List ℕ) (hs : List ℕ) :
    (js.foldl (stepN w z.1.val z.2.val) hs).map (Nat.cast : ℕ → V)
      = js.foldl (step (fun j => (dig w j : V)) z) (hs.map Nat.cast) := by
  induction js generalizing hs with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    simp only [stepN, step, sq3, List.map_append, List.map_cons, List.map_nil, dot_cast, pow_two]
    rw [ZMod.natCast_mod]
    push_cast [ZMod.natCast_zmod_val]
    rfl

lemma TN_eq (w z1 z2 : ℕ) : TN w z1 z2 = TNloop w z1 z2 := by
  have hr : List.range 9 = [0,1,2,3,4,5,6,7,8] := rfl
  unfold TN TNloop
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, stepN, gA, gB, gBeta, gL, List.getD_cons_zero, List.getD_cons_succ,
    List.nil_append, List.cons_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil]

lemma TN_cast (w : ℕ) (z : Pt) : ((TN w z.1.val z.2.val : ℕ) : V) = T (fun j => (dig w j : V)) z := by
  have h := fold_cast w z (List.range 9) []
  simp only [List.map_nil] at h
  rw [TN_eq]
  unfold TNloop T tvals
  rw [ZMod.natCast_mod, ← dot_cast, h]

lemma tmpl_cast (w : ℕ) (z : Pt) :
    ((dig (tmplC w) (idx z) : ℕ) : V) = T (fun j => (dig w j : V)) z - T (fun j => (dig w j : V)) (0, 0) := by
  have h0 := TN_cast w (0, 0)
  have h0' : (0 : V).val = 0 := rfl
  simp only [h0'] at h0
  unfold tmplC idx
  rw [dig_enc9 (tv w) (fun a b => Nat.mod_lt _ (by decide)) _ _ (ZMod.val_lt _) (ZMod.val_lt _)]
  unfold tv
  rw [ZMod.natCast_mod]
  push_cast
  rw [TN_cast, h0, two_eq_neg_one]
  ring

lemma val_comb (a b : ℕ) (x y : V) :
    (a : V) * x + (b : V) * y = (((a * x.val + b * y.val) % 3 : ℕ) : V) := by
  rw [ZMod.natCast_mod]
  push_cast [ZMod.natCast_zmod_val]
  rfl

lemma act_cast (n r : ℕ) (z : Pt) : ((dig (actC n r) (idx z) : ℕ) : V) = act (tr n) (fnOf r) z := by
  unfold actC idx
  rw [dig_enc9 (av n r) (fun a b => Nat.mod_lt _ (by decide)) _ _ (ZMod.val_lt _) (ZMod.val_lt _)]
  have v1 : (((dig n 0 * z.1.val + dig n 1 * z.2.val) % 3 : ℕ) : V).val
      = (dig n 0 * z.1.val + dig n 1 * z.2.val) % 3 := ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
  have v2 : (((dig n 2 * z.1.val + dig n 3 * z.2.val) % 3 : ℕ) : V).val
      = (dig n 2 * z.1.val + dig n 3 * z.2.val) % 3 := ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
  have z0 : fnOf r (0, 0) = (dig r 0 : ℕ) := rfl
  unfold act tr
  simp only []
  rw [z0, val_comb (dig n 0) (dig n 1) z.1 z.2, val_comb (dig n 2) (dig n 3) z.1 z.2]
  unfold fnOf idx
  simp only [v1, v2]
  unfold av av2
  generalize (dig n 0 * z.1.val + dig n 1 * z.2.val) % 3 = y1
  generalize (dig n 2 * z.1.val + dig n 3 * z.2.val) % 3 = y2
  rw [ZMod.natCast_mod]
  push_cast
  rw [two_eq_neg_one]
  ring

lemma good_of_witness (n w r : ℕ) (h : tmplC w = actC n r) : Good (tr n) (fnOf r) := by
  refine ⟨fun j => (dig w j : V), fun z => ?_⟩
  rw [← tmpl_cast w z, h, act_cast]

lemma mem_fails (r : ℕ) (ns : List ℕ) (data : ℕ) :
    ∀ n ∈ ns, n ∈ fails r ns data ∨ ∃ w, tmplC w = actC n r := by
  induction ns generalizing data with
  | nil => intro n hn; simp at hn
  | cons m ms ih =>
    intro n hn
    unfold fails
    split
    · rename_i hw
      rcases List.mem_cons.mp hn with rfl | hn'
      · exact Or.inr ⟨_, by simpa using hw⟩
      · exact ih _ n hn'
    · rcases List.mem_cons.mp hn with rfl | hn'
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih _ n hn' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-! ## The set of 432 changes of variables -/

def trs : Finset Tr := (trCodes.map tr).toFinset

def enc (t : Tr) : ℕ :=
  t.a.val + 3 * t.b.val + 9 * t.c.val + 27 * t.d.val + 81 * t.s.val + 243 * t.m1.val + 729 * t.m2.val

lemma enc_tr (n : ℕ) (hn : n < 2187) : enc (tr n) = n := by
  have v : ∀ k, ((dig n k : ℕ) : V).val = dig n k := fun k => ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
  unfold enc tr
  simp only [v]
  unfold dig
  norm_num
  omega

lemma card_trs : trs.card = 432 := by
  have hl : trCodes.length = 432 := by decide +kernel
  have hnd : (trCodes.map tr).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro a ha b hb h
    have la := List.mem_range.mp (List.mem_filter.mp ha).1
    have lb := List.mem_range.mp (List.mem_filter.mp hb).1
    rw [← enc_tr a la, ← enc_tr b lb, h]
  rw [trs, List.toFinset_card_of_nodup hnd, List.length_map, hl]

lemma valid_mem (t : Tr) (ht : t.valid) : t ∈ trs := by
  have la := ZMod.val_lt t.a
  have lb := ZMod.val_lt t.b
  have lc := ZMod.val_lt t.c
  have ld := ZMod.val_lt t.d
  have ls := ZMod.val_lt t.s
  have l1 := ZMod.val_lt t.m1
  have l2 := ZMod.val_lt t.m2
  have d0 : dig (enc t) 0 = t.a.val := by unfold dig enc; omega
  have d1 : dig (enc t) 1 = t.b.val := by unfold dig enc; omega
  have d2 : dig (enc t) 2 = t.c.val := by unfold dig enc; omega
  have d3 : dig (enc t) 3 = t.d.val := by unfold dig enc; omega
  have d4 : dig (enc t) 4 = t.s.val := by unfold dig enc; omega
  have d5 : dig (enc t) 5 = t.m1.val := by unfold dig enc; omega
  have d6 : dig (enc t) 6 = t.m2.val := by unfold dig enc; omega
  have htr : tr (enc t) = t := by
    unfold tr
    rw [d0, d1, d2, d3, d4, d5, d6]
    simp only [ZMod.natCast_zmod_val]
  have hv : validN (enc t) = true := by
    have hdet : (t.a.val * t.d.val + 2 * (t.b.val * t.c.val)) % 3 = 1 := by
      have : ((t.a.val * t.d.val + 2 * (t.b.val * t.c.val) : ℕ) : V) = 1 := by
        push_cast [ZMod.natCast_zmod_val]
        have h := ht.1
        rw [two_eq_neg_one]
        linear_combination h
      have h2 := congrArg ZMod.val this
      rwa [ZMod.val_natCast] at h2
    have hs : t.s.val ≠ 0 := fun h => ht.2 ((ZMod.val_eq_zero _).mp h)
    unfold validN
    rw [d0, d1, d2, d3, d4, hdet]
    simpa using hs
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨enc t, ?_, htr⟩)
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hv⟩
  unfold enc
  omega

lemma valid_tr (n : ℕ) (hv : validN n = true) : (tr n).valid := by
  unfold validN at hv
  rw [Bool.and_eq_true] at hv
  have h1 : (dig n 0 * dig n 3 + 2 * (dig n 1 * dig n 2)) % 3 = 1 := by simpa using hv.1
  have h2 : dig n 4 ≠ 0 := by simpa using hv.2
  have h3 : dig n 4 < 3 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_⟩
  · have h := congrArg (Nat.cast : ℕ → V) h1
    push_cast [ZMod.natCast_mod] at h
    rw [two_eq_neg_one] at h
    show (dig n 0 : V) * (dig n 3 : V) - (dig n 1 : V) * (dig n 2 : V) = 1
    linear_combination h
  · show ((dig n 4 : ℕ) : V) ≠ 0
    have : dig n 4 = 1 ∨ dig n 4 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide

lemma valid_of_mem (t : Tr) (ht : t ∈ trs) : t.valid := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact valid_tr n (List.mem_filter.mp hn).2

lemma sq_one (x : V) (hx : x ≠ 0) : x ^ 2 = 1 := by
  revert x; decide

lemma valid_comp (t s : Tr) (ht : t.valid) (hs : s.valid) : (comp t s).valid := by
  refine ⟨?_, ?_⟩
  · show (s.a * t.a + s.b * t.c) * (s.c * t.b + s.d * t.d) - (s.a * t.b + s.b * t.d) * (s.c * t.a + s.d * t.c) = 1
    have h1 := ht.1
    have h2 := hs.1
    linear_combination (s.a * s.d - s.b * s.c) * h1 + h2
  · show t.s * s.s ≠ 0
    have key : ∀ x y : V, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    exact key _ _ ht.2 hs.2

lemma act_act (t s : Tr) (g : Pt → V) (hs : s.valid) : act t (act s g) = act (comp t s) g := by
  funext z
  have hdet := hs.1
  have hss := sq_one s.s hs.2
  have p : ((s.a * (t.a * z.1 + t.b * z.2) + s.b * (t.c * z.1 + t.d * z.2),
        s.c * (t.a * z.1 + t.b * z.2) + s.d * (t.c * z.1 + t.d * z.2)) : Pt)
      = ((comp t s).a * z.1 + (comp t s).b * z.2, (comp t s).c * z.1 + (comp t s).d * z.2) := by
    simp only [comp, Prod.mk.injEq]
    constructor <;> ring
  have q1 : (comp t s).a * z.1 + (comp t s).b * z.2
      = s.a * (t.a * z.1 + t.b * z.2) + s.b * (t.c * z.1 + t.d * z.2) := (congrArg Prod.fst p).symm
  have q2 : (comp t s).c * z.1 + (comp t s).d * z.2
      = s.c * (t.a * z.1 + t.b * z.2) + s.d * (t.c * z.1 + t.d * z.2) := (congrArg Prod.snd p).symm
  have z0 : act s g (0, 0) = 0 := by simp [act]
  unfold act
  simp only []
  rw [show (s.s * (g (s.a * 0 + s.b * 0, s.c * 0 + s.d * 0) - g (0, 0)
      - (s.m1 * (s.a * 0 + s.b * 0) + s.m2 * (s.c * 0 + s.d * 0)))) = 0 by simp]
  rw [q1, q2]
  show t.s * (s.s * (g (_, _) - g (0, 0) - _) - 0 - _) = (t.s * s.s) * (g (_, _) - g (0, 0) - _)
  simp only [comp]
  generalize g (s.a * (t.a * z.1 + t.b * z.2) + s.b * (t.c * z.1 + t.d * z.2),
      s.c * (t.a * z.1 + t.b * z.2) + s.d * (t.c * z.1 + t.d * z.2)) = G
  generalize t.a * z.1 + t.b * z.2 = u1
  generalize t.c * z.1 + t.d * z.2 = u2
  linear_combination (t.s * (t.m1 * u1 + t.m2 * u2) * (s.a * s.d - s.b * s.c)) * hss
    + (t.s * (t.m1 * u1 + t.m2 * u2)) * hdet

lemma uncomp_comp (t s : Tr) (hs : s.valid) : uncomp s (comp t s) = t := by
  have hdet := hs.1
  have hss := sq_one s.s hs.2
  obtain ⟨ta, tb, tc, td, tsg, tm1, tm2⟩ := t
  simp only [uncomp, comp, Tr.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ta * hdet
  · linear_combination tb * hdet
  · linear_combination tc * hdet
  · linear_combination td * hdet
  · linear_combination tsg * hss
  · linear_combination (tm1 * (s.a * s.d - s.b * s.c)) * hss + tm1 * hdet
  · linear_combination (tm2 * (s.a * s.d - s.b * s.c)) * hss + tm2 * hdet

/-! ## At most 45 bad changes for every normalised function -/

lemma bad_rep (i : ℕ) (hi : i < 26) [DecidablePred fun t => Good t (fnOf (reps i))] :
    (trs.filter fun t => ¬ Good t (fnOf (reps i))).card ≤ 45 := by
  have hlen : (fails (reps i) trCodes (witData.getD i 0)).length ≤ 45 := rep_check i hi
  have hsub : (trs.filter fun t => ¬ Good t (fnOf (reps i)))
      ⊆ ((fails (reps i) trCodes (witData.getD i 0)).map tr).toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht.1)
    rcases mem_fails (reps i) trCodes (witData.getD i 0) n hn with hf | ⟨w, hw⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hf, rfl⟩)
    · exact absurd (good_of_witness n w (reps i) hw) ht.2
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((fails (reps i) trCodes (witData.getD i 0)).map tr).length := List.toFinset_card_le _
    _ ≤ 45 := by rw [List.length_map]; exact hlen

lemma orbOK_spec (k m data : ℕ) (h : orbOK k m data = true) :
    ∀ j < k, ∃ n i, i < 26 ∧ validN n = true ∧ actC n (reps i) = 3 * (m + j) := by
  induction k generalizing m data with
  | zero => intro j hj; omega
  | succ k ih =>
    unfold orbOK at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro j hj
    cases j with
    | zero => exact ⟨_, _, of_decide_eq_true h1, h2, by simpa using h3⟩
    | succ j =>
      obtain ⟨n, i, hi, hn, ha⟩ := ih (m + 1) _ h4 j (by omega)
      exact ⟨n, i, hi, hn, by rw [ha]; ring⟩

lemma orbit_cover (g : Pt → V) (hg : g (0, 0) = 0) :
    ∃ i < 26, ∃ s : Tr, s.valid ∧ act s (fnOf (reps i)) = g := by
  let v : ℕ → ℕ → ℕ := fun a b => (g ((a : V), (b : V))).val
  have lt3 : ∀ a b, v a b < 3 := fun a b => ZMod.val_lt _
  have h00 : v 0 0 = 0 := by simp [v, hg]
  obtain ⟨m, hm⟩ : ∃ m, m = v 0 1 + 3 * v 0 2 + 9 * v 1 0 + 27 * v 1 1 + 81 * v 1 2 + 243 * v 2 0
      + 729 * v 2 1 + 2187 * v 2 2 := ⟨_, rfl⟩
  have hm' : m < 6561 := by
    have := lt3 0 1; have := lt3 0 2; have := lt3 1 0; have := lt3 1 1
    have := lt3 1 2; have := lt3 2 0; have := lt3 2 1; have := lt3 2 2
    omega
  have hchk := List.all_eq_true.mp orbit_check (m / 243) (List.mem_range.mpr (by omega))
  obtain ⟨n, i, hi, hn, hact⟩ := orbOK_spec _ _ _ hchk (m % 243) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod m 243] at hact
  refine ⟨i, hi, tr n, valid_tr n hn, ?_⟩
  funext z
  have henc : 3 * m = enc9 (v 0 0) (v 0 1) (v 0 2) (v 1 0) (v 1 1) (v 1 2) (v 2 0) (v 2 1) (v 2 2) := by
    rw [h00]; unfold enc9; omega
  have hd : dig (3 * m) (idx z) = v z.1.val z.2.val := by
    rw [henc]; exact dig_enc9 v lt3 _ _ (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← act_cast n (reps i) z, hact, hd]
  obtain ⟨a, b⟩ := z
  simp [v, ZMod.natCast_zmod_val]

lemma bad_le (g : Pt → V) (hg : g (0, 0) = 0) [DecidablePred fun t => Good t g] :
    (trs.filter fun t => ¬ Good t g).card ≤ 45 := by
  classical
  obtain ⟨i, hi, s, hs, rfl⟩ := orbit_cover g hg
  have hgood : ∀ t, Good t (act s (fnOf (reps i))) ↔ Good (comp t s) (fnOf (reps i)) := by
    intro t
    unfold Good
    rw [act_act t s (fnOf (reps i)) hs]
  refine le_trans ?_ (bad_rep i hi)
  refine Finset.card_le_card_of_injOn (fun t => comp t s) ?_ ?_
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨valid_mem _ (valid_comp t s (valid_of_mem t ht'.1) hs), ?_⟩
    exact fun h => ht'.2 ((hgood t).mpr h)
  · intro t1 _ t2 _ h
    have := congrArg (uncomp s) h
    rwa [uncomp_comp t1 s hs, uncomp_comp t2 s hs] at this

/-! ## The first two variables: nine basis functions from six squares -/

/-- the nine basis functions of a point `(a, b)`: 1, a, b and six squares -/
def basisN (a b : ℕ) : List ℕ :=
  [1, a, b, a * a, b * b, (a + b) * (a + b), (a * a + b) * (a * a + b), (a + b * b) * (a + b * b),
    (a * a + b * b) * (a * a + b * b)]

def B (w : Pt) (m : Fin 9) : V := ((basisN w.1.val w.2.val).getD m.val 0 : ℕ)

def M (m : Fin 9) (q : Pt) : V := (((minv.getD m.val []).getD (idx q) 0 : ℕ) : V)

lemma idx_lt (z : Pt) : idx z < 9 := by
  have h1 := ZMod.val_lt z.1
  have h2 := ZMod.val_lt z.2
  unfold idx
  omega

lemma idx_inj (q w : Pt) (h : idx q = idx w) : q = w := by
  unfold idx at h
  have h1 := ZMod.val_lt q.2
  have h2 := ZMod.val_lt w.2
  have a : q.1.val = w.1.val := by omega
  have b : q.2.val = w.2.val := by omega
  exact Prod.ext (ZMod.val_injective 3 a) (ZMod.val_injective 3 b)

lemma inv_check : ∀ p < 9, ∀ a < 3, ∀ b < 3,
    (∑ m : Fin 9, (minv.getD m.val []).getD p 0 * (basisN a b).getD m.val 0) % 3
      = if p = 3 * a + b then 1 else 0 := by
  decide +kernel

lemma M_inverse (q w : Pt) : ∑ m, M m q * B w m = if q = w then 1 else 0 := by
  have h := inv_check (idx q) (idx_lt q) w.1.val (ZMod.val_lt _) w.2.val (ZMod.val_lt _)
  have e : ∑ m, M m q * B w m
      = (((∑ m : Fin 9, (minv.getD m.val []).getD (idx q) 0 * (basisN w.1.val w.2.val).getD m.val 0) % 3 : ℕ) : V) := by
    rw [ZMod.natCast_mod, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; rfl
  have key : idx q = 3 * w.1.val + w.2.val ↔ q = w :=
    ⟨fun h' => idx_inj q w h', fun h' => by rw [h']; rfl⟩
  rw [e, h]
  simp only [key]
  split <;> simp

def kappa (h : Pt → V) (m : Fin 9) : V := ∑ q, M m q * h q

lemma interp (h : Pt → V) (w : Pt) : ∑ m, kappa h m * B w m = h w := by
  unfold kappa
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ q : Pt, ∑ m, M m q * h q * B w m = h q * (if q = w then 1 else 0) := by
    intro q
    rw [← M_inverse q w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ w h]
  simp

/-- the six squares of the first two variables -/
def outer : List Gate :=
  [⟨![1,0,0,0], [], 0⟩, ⟨![0,1,0,0], [], 0⟩, ⟨![1,1,0,0], [], 0⟩, ⟨![0,1,0,0], [1], 0⟩,
   ⟨![1,0,0,0], [0,1], 0⟩, ⟨![0,0,0,0], [1,1], 0⟩]

def Gs (w : Pt) : List V := [B w 3, B w 4, B w 5, B w 6, B w 7, B w 8]

lemma run_outer (x : Fin 4 → V) : run x outer [] = Gs (x 0, x 1) := by
  simp [outer, run, lin, dot, Gs, B, basisN, Fin.sum_univ_four, ZMod.natCast_zmod_val] <;> ring_nf <;> simp

/-- template gate `j`: its shift is the combination `k` of the nine basis functions, its inputs are changed by `t` -/
def tgate (t : Tr) (k : Fin 9 → V) (j : ℕ) : Gate :=
  { inp := ![k 1, k 2, (gA j : V) * t.d - (gB j : V) * t.c, (gB j : V) * t.a - (gA j : V) * t.b]
    prev := [k 3, k 4, k 5, k 6, k 7, k 8] ++ (gBeta j).map Nat.cast
    const := k 0 }

def ogate (t : Tr) (k : Fin 9 → V) : Gate :=
  { inp := ![k 1, k 2, t.m1, t.m2]
    prev := [k 3, k 4, k 5, k 6, k 7, k 8] ++ gL.map (fun l => t.s * (l : V))
    const := k 0 }

lemma dot_append (a b c d : List V) (h : a.length = c.length) : dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  unfold dot
  rw [List.zipWith_append h, List.sum_append]

lemma sum_B (k : Fin 9 → V) (w : Pt) :
    ∑ m, k m * B w m = k 0 + k 1 * w.1 + k 2 * w.2 + dot [k 3, k 4, k 5, k 6, k 7, k 8] (Gs w) := by
  simp [Fin.sum_univ_succ, B, basisN, Gs, dot, ZMod.natCast_zmod_val]
  ring

lemma dot_scale (s : V) (a : List ℕ) (b : List V) :
    dot (a.map (fun l => s * (l : V))) b = s * dot (a.map Nat.cast) b := by
  induction a generalizing b with
  | nil => simp [dot]
  | cons x xs ih =>
    cases b with
    | nil => simp [dot]
    | cons y ys =>
      have := ih ys
      simp [dot] at this ⊢
      rw [this]
      ring

lemma run_template (x : Fin 4 → V) (t : Tr) (k : ℕ → Fin 9 → V) (c : ℕ → V)
    (hk : ∀ j, ∑ m, k j m * B (x 0, x 1) m = c j) (js : List ℕ) (hs : List V) :
    run x (js.map fun j => tgate t (k j) j) (Gs (x 0, x 1) ++ hs)
      = Gs (x 0, x 1) ++ js.foldl (step c (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2)) hs := by
  induction js generalizing hs with
  | nil => simp [run]
  | cons j js ih =>
    have hl : lin x (Gs (x 0, x 1) ++ hs) (tgate t (k j) j)
        = c j + (gA j : V) * (t.d * x 2 - t.b * x 3) + (gB j : V) * (t.a * x 3 - t.c * x 2)
          + dot ((gBeta j).map Nat.cast) hs := by
      unfold lin tgate
      rw [dot_append _ _ _ _ (by rfl), ← hk j, sum_B]
      simp [Fin.sum_univ_four]
      ring
    simp only [List.map_cons, run, List.foldl_cons]
    rw [hl, List.append_assoc, ih]
    rfl

/-! ## The theorem -/

/-- **R(4) ≤ 15**: every function of four variables over F3 needs at most 15 squarings. -/
theorem R4_le_15 (f : (Fin 4 → V) → V) :
    ∃ p : Program, p.squares.length ≤ 15 ∧ ∀ x, p.eval x = f x := by
  classical
  let g : Pt → Pt → V := fun w y => f ![w.1, w.2, y.1, y.2]
  let n : Pt → Pt → V := fun w y => g w y - g w (0, 0)
  have hn0 : ∀ w, n w (0, 0) = 0 := fun w => by simp [n]
  have hex : ∃ t ∈ trs, ∀ w, Good t (n w) := by
    by_contra h
    have hsub : trs ⊆ Finset.univ.biUnion fun w => trs.filter fun t => ¬ Good t (n w) := by
      intro t ht
      have : ∃ w, ¬ Good t (n w) := by
        by_contra h'
        exact h ⟨t, ht, fun w => by_contra fun hw => h' ⟨w, hw⟩⟩
      obtain ⟨w, hw⟩ := this
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, hw⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.biUnion fun w => trs.filter fun t => ¬ Good t (n w)).card ≤ ∑ w : Pt, 45 :=
      le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun w _ => bad_le (n w) (hn0 w))
    have h3 : (∑ w : Pt, 45) = 405 := by rw [Finset.sum_const, Finset.card_univ]; rfl
    rw [card_trs] at h1
    omega
  obtain ⟨t, ht, hgood⟩ := hex
  have hv := valid_of_mem t ht
  choose c hc using hgood
  let off : Pt → V := fun w => g w (0, 0) - t.s * T (c w) (0, 0)
  let k : ℕ → Fin 9 → V := fun j => kappa fun w => c w j
  refine ⟨⟨outer ++ (List.range 9).map (fun j => tgate t (k j) j), ogate t (kappa off)⟩, ?_, ?_⟩
  · simp [outer]
  intro x
  have hrun : run x (outer ++ (List.range 9).map (fun j => tgate t (k j) j)) []
      = Gs (x 0, x 1) ++ tvals (c (x 0, x 1)) (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2) := by
    have happ : ∀ (a b : List Gate) (v : List V), run x (a ++ b) v = run x b (run x a v) := by
      intro a b v
      induction a generalizing v with
      | nil => rfl
      | cons g gs ih => simp [run, ih]
    rw [happ, run_outer]
    have := run_template x t k (c (x 0, x 1)) (fun j => interp (fun w => c w j) (x 0, x 1)) (List.range 9) []
    rw [List.append_nil] at this
    exact this
  have hdet := hv.1
  have hss := sq_one t.s hv.2
  have hz1 : t.a * (t.d * x 2 - t.b * x 3) + t.b * (t.a * x 3 - t.c * x 2) = x 2 := by
    linear_combination (x 2) * hdet
  have hz2 : t.c * (t.d * x 2 - t.b * x 3) + t.d * (t.a * x 3 - t.c * x 2) = x 3 := by
    linear_combination (x 3) * hdet
  have hg := hc (x 0, x 1) (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2)
  have hact : act t (n (x 0, x 1)) (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2)
      = t.s * (g (x 0, x 1) (x 2, x 3) - g (x 0, x 1) (0, 0) - (t.m1 * x 2 + t.m2 * x 3)) := by
    unfold act
    simp only []
    rw [hz1, hz2, hn0]
    simp only [n, sub_zero]
  rw [hact] at hg
  have hx : g (x 0, x 1) (x 2, x 3) = f x := by
    have : (![x 0, x 1, x 2, x 3] : Fin 4 → V) = x := by
      funext i; fin_cases i <;> rfl
    simp only [g, this]
  show lin x (run x (outer ++ (List.range 9).map (fun j => tgate t (k j) j)) []) (ogate t (kappa off)) = f x
  rw [hrun]
  unfold lin ogate
  rw [dot_append _ _ _ _ (by rfl), dot_scale]
  have hoff := interp off (x 0, x 1)
  rw [sum_B] at hoff
  have hT : dot (gL.map Nat.cast) (tvals (c (x 0, x 1)) (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2))
      = T (c (x 0, x 1)) (t.d * x 2 - t.b * x 3, t.a * x 3 - t.c * x 2) := rfl
  rw [hT, ← hx]
  simp [Fin.sum_univ_four]
  simp only [off] at hoff
  linear_combination hoff + t.s * hg + (g (x 0, x 1) (x 2, x 3) - g (x 0, x 1) (0, 0) - (t.m1 * x 2 + t.m2 * x 3)) * hss

end PrimeAtta

#print axioms PrimeAtta.R4_le_15
