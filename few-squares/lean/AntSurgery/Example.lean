module

public import AntSurgery.Facts
import all AntSurgery.Facts
import all AntSurgery.Reasons
import all AntSurgery.NoContact
import AntSurgery.Walk

/-!
# A gap without contact, checked to the end

The walk from the black square `(0, 2)` is on the highway from step 316 on and goes to the north-west. The square `(-8, 15)` lies on its way
and is reached after 739 steps. The strip `15 ≤ y - x < 19` between them is clean, and after the second square the ant never comes back to
it. So the facts of `Facts.lean` hold, and the strip can be taken out or repeated: **every start with the squares `(0, 2)` and
`(-6 - 2m, 13 + 2m)` ends on the highway**. For this the two walks are followed for 831 and for 1,088 steps.

If the second square is `(-8, 11)`, seven steps after it the ant is on the near side of the same strip. Here the facts do not hold, whatever
steps and waiting times are given.

The first steps of a walk are computed by the kernel on a grid that is one natural number. The grid and its steps (`Grid.Shows`) are by the
Codex agent. The poses of the ant are stored in a second number, 18 binary digits for each step.
-/

namespace AntSurgery.Example

open Walk Sides Trail Grid

/-! ## The first steps as one number -/

/-- The square is well inside of the picture. -/
def fits (x y : Nat) : Bool :=
  cond (Nat.ble 1 x) (cond (Nat.ble 1 y) (cond (Nat.ble x 190) (Nat.ble y 190) false) false) false

def pose (x y d : Nat) : Nat := Nat.add (Nat.add x (Nat.mul 256 y)) (Nat.mul 65536 d)

/-- The poses of the first `n` steps, the first one in the last digits. -/
def film (n : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun x y d _ => cond (fits x y) (pose x y d) 0) (fun _ ih x y d g => cond (fits x y)
    (Nat.add (pose x y d) (Nat.mul 262144 (cond (dark g (digit x y))
      (ih (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y) (Nat.mod (Nat.add d 3) 4) (flipped g (digit x y)))
      (ih (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y) (Nat.mod (Nat.add d 1) 4) (flipped g (digit x y))))))
    0) n

/-- The pose number `i`, and its parts. -/
def shot (A i : Nat) : Nat := Nat.mod (Nat.shiftRight A (Nat.mul 18 i)) 262144
def shotX (c : Nat) : Nat := Nat.mod c 256
def shotY (c : Nat) : Nat := Nat.mod (Nat.shiftRight c 8) 256
def shotD (c : Nat) : Nat := Nat.shiftRight c 16

theorem fits_true {x y : Nat} (h : fits x y = true) : (1 ≤ x ∧ x ≤ 190) ∧ 1 ≤ y ∧ y ≤ 190 := by
  unfold fits at h
  simp only [Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩

theorem shot_eq (A i : Nat) : shot A i = A / 2 ^ (18 * i) % 262144 := by
  show (A >>> (18 * i)) % 262144 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem shot_zero {c : Nat} (R : Nat) (hc : c < 262144) : shot (Nat.add c (Nat.mul 262144 R)) 0 = c := by
  rw [shot_eq]
  show (c + 262144 * R) / 2 ^ (18 * 0) % 262144 = c
  rw [show (2 : Nat) ^ (18 * 0) = 1 by rfl]
  omega

theorem shot_succ {c : Nat} (R i : Nat) (hc : c < 262144) : shot (Nat.add c (Nat.mul 262144 R)) (i + 1) = shot R i := by
  rw [shot_eq, shot_eq]
  show (c + 262144 * R) / 2 ^ (18 * (i + 1)) % 262144 = _
  rw [show 18 * (i + 1) = 18 + 18 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 : Nat) ^ 18 = 262144 by rfl,
    show (c + 262144 * R) / 262144 = R by omega]

theorem pose_parts {x y d : Nat} (hx : x ≤ 190) (hy : y ≤ 190) (hd : d < 4) :
    pose x y d < 262144 ∧ shotX (pose x y d) = x ∧ shotY (pose x y d) = y ∧ shotD (pose x y d) = d := by
  have e : pose x y d = x + 256 * y + 65536 * d := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · show pose x y d % 256 = x
    omega
  · show (pose x y d >>> 8) % 256 = y
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by rfl]
    omega
  · show pose x y d >>> 16 = d
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 65536 by rfl]
    omega

/-- The film shows the walk as long as it stays in the picture. -/
theorem film_shows {ox oy : Nat} (n : Nat) (x y d g : Nat) (a : World) (s : Shows ox oy x y d g a) (i : Nat) (hi : i ≤ n)
    (fine : ∀ j, j ≤ i → fits (shotX (shot (film n x y d g) j)) (shotY (shot (film n x y d g) j)) = true) :
    ∃ g', Shows ox oy (shotX (shot (film n x y d g) i)) (shotY (shot (film n x y d g) i)) (shotD (shot (film n x y d g) i)) g'
      (run i a) := by
  have hd : d < 4 := by rw [← s.dir]; exact a.dir.isLt
  cases ok : fits x y with
  | false =>
    have none : film n x y d g = 0 := by
      cases n <;> (show cond (fits x y) _ _ = _; rw [ok]; rfl)
    have := fine 0 (Nat.zero_le i)
    rw [none] at this
    exact absurd this (by decide)
  | true =>
    obtain ⟨hx, hy⟩ := fits_true ok
    obtain ⟨small, px, py, pd⟩ := pose_parts hx.2 hy.2 hd
    induction n generalizing x y d g a i with
    | zero =>
      have e : film 0 x y d g = Nat.add (pose x y d) (Nat.mul 262144 0) := by
        show cond (fits x y) _ _ = _
        rw [ok]; rfl
      obtain rfl : i = 0 := by omega
      rw [e, shot_zero 0 small, px, py, pd]
      exact ⟨g, s⟩
    | succ n ih =>
      obtain ⟨x', y', d', g', e, next⟩ : ∃ x' y' d' g', film (n + 1) x y d g = Nat.add (pose x y d) (Nat.mul 262144 (film n x' y' d' g')) ∧
          Shows ox oy x' y' d' g' (step a) := by
        cases hc : dark g (digit x y) with
        | true =>
          refine ⟨_, _, _, _, ?_, s.step hx hy.1 (t := 3) (by rw [hc]; rfl)⟩
          show cond (fits x y) (Nat.add _ (Nat.mul _ (cond (dark g (digit x y)) _ _))) _ = _
          rw [ok, hc]; rfl
        | false =>
          refine ⟨_, _, _, _, ?_, s.step hx hy.1 (t := 1) (by rw [hc]; rfl)⟩
          show cond (fits x y) (Nat.add _ (Nat.mul _ (cond (dark g (digit x y)) _ _))) _ = _
          rw [ok, hc]; rfl
      rw [e] at fine ⊢
      cases i with
      | zero =>
        rw [shot_zero _ small, px, py, pd]
        exact ⟨g, s⟩
      | succ i =>
        rw [shot_succ _ _ small]
        have fine' : ∀ j, j ≤ i → fits (shotX (shot (film n x' y' d' g') j)) (shotY (shot (film n x' y' d' g') j)) = true := by
          intro j hj
          have := fine (j + 1) (by omega)
          rwa [shot_succ _ _ small] at this
        have hd' : d' < 4 := by rw [← next.dir]; exact (step a).dir.isLt
        cases ok' : fits x' y' with
        | false =>
          have none : film n x' y' d' g' = 0 := by
            cases n <;> (show cond (fits x' y') _ _ = _; rw [ok']; rfl)
          have := fine' 0 (Nat.zero_le i)
          rw [none] at this
          exact absurd this (by decide)
        | true =>
          obtain ⟨hx', hy'⟩ := fits_true ok'
          obtain ⟨small', px', py', pd'⟩ := pose_parts hx'.2 hy'.2 hd'
          exact ih x' y' d' g' (step a) next i (by omega) fine' hd' ok' hx' hy' small' px' py' pd'

/-! ## Loops for the kernel -/

/-- The check holds for all numbers below `n`. -/
def every (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun i ih => cond (p i) ih false) n

theorem every_true {n : Nat} {p : Nat → Bool} (h : every n p = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : cond (p n) (every n p) false = true := h
    cases hp : p n with
    | false => rw [hp] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hp] at h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact ih h lt
      · exact hp

/-- Computes the number `n` first and then goes on with the check `k`. -/
def after (n : Nat) (k : Nat → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem after_eq (n : Nat) (k : Nat → Bool) : after n k = k n := by
  cases n <;> rfl

/-- The square of the pose number `i`; the origin has the coordinates 64 and 64 in the picture. -/
def spot (A i : Nat) : Square := ((shotX (shot A i) : Int) - 64, (shotY (shot A i) : Int) - 64)

def face (A i : Nat) : Nat := shotD (shot A i)

/-- The number `A` has the first `N` steps of the walk of `S`. -/
structure Filmed (S : List Square) (N A : Nat) : Prop where
  pos : ∀ i, i ≤ N → (run i (start S)).pos = spot A i
  dir : ∀ i, i ≤ N → (run i (start S)).dir.val = face A i

theorem filmed {S : List Square} {N g : Nat} (s : Shows 64 64 64 64 0 g (start S))
    (fine : every (N + 1) (fun j => fits (shotX (shot (film N 64 64 0 g) j)) (shotY (shot (film N 64 64 0 g) j))) = true) :
    Filmed S N (film N 64 64 0 g) := by
  have all := fun i (hi : i ≤ N) => film_shows N 64 64 0 g (start S) s i hi fun j hj => every_true fine j (by omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨g', here⟩ := all i hi
    exact Prod.ext here.posx here.posy
  · obtain ⟨g', here⟩ := all i hi
    exact here.dir

/-- The colour that is read decides the next heading. -/
theorem reads_turn (a : World) (n : Nat) : reads a n = decide ((run (n + 1) a).dir.val = ((run n a).dir.val + 3) % 4) := by
  have : (run (n + 1) a).dir = if reads a n then (run n a).dir + 3 else (run n a).dir + 1 := by
    rw [run_succ]; rfl
  rw [this]
  generalize (run n a).dir = d
  cases reads a n <;> revert d <;> decide

/-- The end of a walk, on the film. -/
def ends (S : List Square) (F : Finish) (A : Nat) : Bool :=
  Nat.beq (trail F.heading F.phase).2.val (face A F.time) &&
  (every 312 (fun i => decide (face A (F.time + i + 1) = (face A (F.time + i) + 3) % 4) == colour (F.phase + i)) &&
  (S.all (fun z => decide (level F.heading z + 18 < level F.heading (spot A (F.time + 312)))) &&
  every F.time (fun n => decide (level F.heading (spot A n) + 18 < level F.heading (spot A (F.time + 312))))))

theorem ends_valid {S : List Square} {F : Finish} {N A : Nat} (film : Filmed S N A) (long : F.time + 312 ≤ N)
    (ok : ends S F A = true) : F.Valid S := by
  unfold ends at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨dir, turns, squares, old⟩ := ok
  have last : F.atStep S 312 = spot A (F.time + 312) := film.pos _ long
  refine ⟨Fin.ext ?_, fun i hi => ?_, fun z hz => ?_, fun n hn => ?_⟩
  · rw [film.dir _ (by omega)]
    exact Nat.eq_of_beq_eq_true dir
  · have := eq_of_beq (every_true turns i hi)
    rw [reads_turn, film.dir _ (by omega), film.dir _ (by omega)]
    exact this
  · rw [last]
    exact of_decide_eq_true (List.all_eq_true.mp squares z hz)
  · rw [last, film.pos n (by omega)]
    exact of_decide_eq_true (every_true old n hn)

/-- The grid with the black squares of the list, given by their places in the picture. -/
def paint : List (Nat × Nat) → Nat
  | [] => 0
  | p :: L => Nat.lor (paint L) (Nat.shiftLeft 1 (digit p.1 p.2))

theorem paint_shows (L : List (Nat × Nat)) (small : ∀ p ∈ L, p.1 < 192) :
    Shows 64 64 64 64 0 (paint L) (start (L.map fun p => ((p.1 : Int) - 64, (p.2 : Int) - 64))) := by
  refine ⟨rfl, rfl, rfl, fun i j hi => ?_⟩
  show decide (_ ∈ _) = _
  induction L with
  | nil =>
    rw [show paint [] = 0 from rfl, Nat.zero_testBit]
    simp
  | cons p L ih =>
    have := ih fun p hp => small p (List.mem_cons_of_mem _ hp)
    show _ = (paint L ||| (1 <<< digit p.1 p.2)).testBit (192 * j + i)
    rw [Nat.testBit_or, ← this, Nat.one_shiftLeft, Nat.testBit_two_pow, List.map_cons]
    have hp := small p List.mem_cons_self
    have same : ((i : Int) - (64 : Nat), (j : Int) - (64 : Nat)) = ((p.1 : Int) - 64, (p.2 : Int) - 64) ↔ digit p.1 p.2 = 192 * j + i := by
      show _ ↔ 192 * p.2 + p.1 = 192 * j + i
      rw [Prod.ext_iff]
      simp only
      omega
    rw [Bool.eq_iff_iff]
    simp only [List.mem_cons, same, decide_eq_true_eq, Bool.or_eq_true]
    exact Or.comm

/-! ## The first walk: from the square `(0, 2)` -/

/-- The walk from `(0, 2)` is on the highway from step 316 on. -/
def one : Finish := ⟨316, 6, 0⟩

/-- All visits to the values 15, …, 19 before step 726 are repeated; from step 726 on the values are at least 20; `(-8, 15)` is entered
for the first time at step 739 and `(-8, 11)` at step 563. -/
def oneCheck (A : Nat) : Bool :=
  every 832 (fun j => fits (shotX (shot A j)) (shotY (shot A j))) && (ends [(0, 2)] one A &&
  (every 726 (fun n => cond (decide (15 ≤ along (-1) 1 (spot A n)) && decide (along (-1) 1 (spot A n) ≤ 19))
    (Nat.ble 104 n && every 106 (fun j => decide (spot A (n + j) = plus (spot A (n + j - 104)) (-2, 2)))) true) &&
  (every 104 (fun i => decide (20 ≤ along (-1) 1 (spot A (726 + i)))) &&
  ((decide (spot A 739 = (-8, 15)) && every 739 (fun n => decide (spot A n ≠ (-8, 15)))) &&
  (decide (spot A 563 = (-8, 11)) && every 563 (fun n => decide (spot A n ≠ (-8, 11))))))))

theorem one_checked : after (film 831 64 64 0 (paint [(64, 66)])) oneCheck = true := by decide +kernel

/-! ## The second walk: from the squares `(0, 2)` and `(-8, 15)` -/

/-- This walk is on the highway from step 776 on. -/
def two : Finish := ⟨776, 30, 0⟩

/-- From step 739 on the values are at least 19. -/
def twoCheck (A : Nat) : Bool :=
  every 1089 (fun j => fits (shotX (shot A j)) (shotY (shot A j))) && (ends [(0, 2), (-8, 15)] two A &&
  (every 776 (fun n => cond (Nat.ble 739 n) (decide (19 ≤ along (-1) 1 (spot A n))) true) &&
  every 104 (fun i => decide (19 ≤ along (-1) 1 (spot A (776 + i))))))

theorem two_checked : after (film 1088 64 64 0 (paint [(64, 66), (56, 79)])) twoCheck = true := by decide +kernel

/-! ## The third walk: from the squares `(0, 2)` and `(-8, 11)` -/

/-- After 570 steps the ant is on a square with a value below 15. -/
def backCheck (A : Nat) : Bool :=
  every 571 (fun j => fits (shotX (shot A j)) (shotY (shot A j))) && decide (along (-1) 1 (spot A 570) < 15)

theorem back_checked : after (film 570 64 64 0 (paint [(64, 66), (56, 75)])) backCheck = true := by decide +kernel

/-! ## The facts -/

theorem one_facts : ∃ A, Filmed [(0, 2)] 831 A ∧ oneCheck A = true := by
  have ok := one_checked
  rw [after_eq] at ok
  have fine := ok
  unfold oneCheck at fine
  rw [Bool.and_eq_true] at fine
  exact ⟨_, filmed (paint_shows [(64, 66)] (by decide)) fine.1, ok⟩

theorem two_facts : ∃ A, Filmed [(0, 2), (-8, 15)] 1088 A ∧ twoCheck A = true := by
  have ok := two_checked
  rw [after_eq] at ok
  have fine := ok
  unfold twoCheck at fine
  rw [Bool.and_eq_true] at fine
  exact ⟨_, filmed (paint_shows [(64, 66), (56, 79)] (by decide)) fine.1, ok⟩

theorem one_zone : ZoneFacts [(0, 2)] ⟨one, 410⟩ (-1) 1 15 19 := by
  obtain ⟨A, film, ok⟩ := one_facts
  unfold oneCheck at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, visits, gone, _⟩ := ok
  have far : ∀ i, i < 104 → 20 ≤ along (-1) 1 (one.atStep [(0, 2)] (410 + i)) := by
    intro i hi
    have : one.atStep [(0, 2)] (410 + i) = spot A (726 + i) := by
      show (run (316 + (410 + i)) _).pos = _
      rw [show 316 + (410 + i) = 726 + i by omega]
      exact film.pos _ (by omega)
    rw [this]
    exact of_decide_eq_true (every_true gone i hi)
  refine ⟨fun n hn lo hi => ?_, Or.inr ⟨by decide, fun i hi => ?_⟩, Or.inr ⟨by decide, far⟩, Or.inr ?_⟩
  · have hn : n < 726 := hn
    have := every_true visits n hn
    rw [film.pos n (by omega)] at lo hi
    rw [decide_eq_true lo, decide_eq_true hi] at this
    have this : (Nat.ble 104 n && every 106 _) = true := this
    rw [Bool.and_eq_true] at this
    have late : 104 ≤ n := Nat.le_of_ble_eq_true this.1
    refine ⟨late, 1, Or.inl rfl, fun j hj => ?_⟩
    rw [film.pos _ (by omega), film.pos _ (by omega)]
    exact of_decide_eq_true (every_true this.2 j hj)
  · have : 20 ≤ along (-1) 1 (one.atStep [(0, 2)] (410 + i)) := far i hi
    show 15 ≤ along (-1) 1 (one.atStep [(0, 2)] (410 + i))
    omega
  · exact far 0 (by decide)

theorem one_first : First (start [(0, 2)]) (-8, 15) 739 := by
  obtain ⟨A, film, ok⟩ := one_facts
  unfold oneCheck at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, ⟨on, off⟩, _⟩ := ok
  refine ⟨?_, fun m hm => ?_⟩
  · rw [film.pos _ (by decide)]
    exact of_decide_eq_true on
  · rw [film.pos _ (by omega)]
    exact of_decide_eq_true (every_true off m hm)

theorem one_square : SquareFacts [(0, 2)] (-8, 15) [] 739 (-1) 1 (15 + 4 * (1 : Nat)) true := by
  refine ⟨by decide, one_first, fun z hz => absurd hz List.not_mem_nil, fun z hz => ?_⟩
  obtain rfl : z = (-8, 15) := by simpa using hz
  decide

theorem one_first_near : First (start [(0, 2)]) (-8, 11) 563 := by
  obtain ⟨A, film, ok⟩ := one_facts
  unfold oneCheck at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, _, on, off⟩ := ok
  refine ⟨?_, fun m hm => ?_⟩
  · rw [film.pos _ (by decide)]
    exact of_decide_eq_true on
  · rw [film.pos _ (by omega)]
    exact of_decide_eq_true (every_true off m hm)

theorem one_valid : one.Valid [(0, 2)] := by
  obtain ⟨A, film, ok⟩ := one_facts
  unfold oneCheck at ok
  simp only [Bool.and_eq_true] at ok
  exact ends_valid film (by decide) ok.2.1

theorem two_valid : two.Valid [(0, 2), (-8, 15)] := by
  obtain ⟨A, film, ok⟩ := two_facts
  unfold twoCheck at ok
  simp only [Bool.and_eq_true] at ok
  exact ends_valid film (by decide) ok.2.1

/-- After the second square the ant does not come back to the strip, and not to its upper line either. -/
theorem two_stays (x : Int) (hx : x ≤ 19) : SideFacts [(0, 2), (-8, 15)] ⟨two, 0⟩ 739 (-1) 1 x true := by
  obtain ⟨A, film, ok⟩ := two_facts
  unfold twoCheck at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, stays, gone⟩ := ok
  have far : ∀ i, i < 104 → 19 ≤ along (-1) 1 (run (776 + i) (start [(0, 2), (-8, 15)])).pos := by
    intro i hi
    rw [film.pos _ (by omega)]
    exact of_decide_eq_true (every_true gone i hi)
  refine ⟨fun n hn late => ?_, Or.inr ⟨by decide, fun i hi => ?_⟩, ?_⟩
  · have hn : n < 776 := hn
    have := every_true stays n hn
    rw [Nat.ble_eq_true_of_le late] at this
    have this : 19 ≤ along (-1) 1 (spot A n) := of_decide_eq_true this
    show x ≤ _
    rw [film.pos _ (by omega)]
    omega
  · have := far i hi
    have e : two.atStep [(0, 2), (-8, 15)] ((⟨two, 0⟩ : Halt).wait + i) = (run (776 + i) (start [(0, 2), (-8, 15)])).pos := by
      show (run (776 + (0 + i)) _).pos = _
      rw [Nat.zero_add]
    rw [e]
    omega
  · have : 19 ≤ along (-1) 1 (run 776 (start [(0, 2), (-8, 15)])).pos := far 0 (by decide)
    show x ≤ along (-1) 1 (run 776 (start [(0, 2), (-8, 15)])).pos
    omega

public section

/-- The strip `15 ≤ y - x < 19` in the zone `15 ≤ y - x < 20`, with `m` copies. The first square lies before it. -/
@[expose] def gap (m : Nat) : FreeGap := { s := -1, t := 1, line := 15, width := 1, low := 15, high := 20, copies := m, up := true, before := 1 }

theorem only (y : Square) (hy : y ∈ [((0 : Int), (2 : Int))]) :
    ¬((15 : Int) ≤ along (-1) 1 y ∧ along (-1) 1 y < 15 + 4 * (1 : Nat)) := by
  obtain rfl : y = (0, 2) := by simpa using hy
  decide

/-- The ends of the two walks. -/
@[expose] def halts : Nat → Halt
  | 1 => ⟨⟨316, 6, 0⟩, 410⟩
  | _ => ⟨⟨776, 30, 0⟩, 0⟩

/-- **The facts hold** for `(0, 2)` and `(-8, 15)` and the strip between them, with any number of copies. -/
theorem facts (m : Nat) : Facts [(0, 2), (-8, 15)] halts (fun _ => 739) [gap m] [] := by
  have free : FreeFacts [(0, 2), (-8, 15)] halts (fun _ => 739) (gap m) := by
    refine ⟨⟨Or.inr rfl, Or.inl rfl⟩, show (0 : Int) < 15 by decide, show (15 : Int) ≤ 15 ∧ (15 : Int) + 4 * (1 : Nat) ≤ 20 by decide,
      show (15 : Int) + 5 ≤ 20 by decide, only, one_zone, ⟨(-8, 15), rfl, one_square⟩, fun l hl hl' => ?_⟩
    · have hl : l ≤ 2 := hl
      have hl' : 1 < l := hl'
      obtain rfl : l = 2 := by omega
      refine two_stays _ ?_
      show oldLine 15 1 m true ≤ 19
      unfold oldLine
      split <;> decide
  refine ⟨fun l hl which => ?_, by simpa using free, by simp, by simp, by simp, by simp⟩
  have hl : l ≤ 2 := hl
  rcases l with _ | _ | _ | l
  · rcases which with h | ⟨c, hc, h⟩
    · exact absurd h (by decide)
    · obtain rfl : c = gap m := by simpa using hc
      exact absurd h (show ¬1 ≤ 0 by decide)
  · exact one_valid
  · exact two_valid
  · omega

/-- **An infinite family.** Every start with the two squares `(0, 2)` and `(-6 - 2m, 13 + 2m)` ends on the highway. -/
theorem family (m : Nat) : Highway (start [(0, 2), (-6 - 2 * (m : Int), 13 + 2 * (m : Int))]) := by
  have := (facts m).highway [] rfl
  have e : varied [(0, 2), (-8, 15)] (strips [gap m] ++ []) = [(0, 2), (-6 - 2 * (m : Int), 13 + 2 * (m : Int))] := by
    have a : place (strips [gap m] ++ []) (0, 2) = (0, 2) := by
      show plus (0, 2) (periods (-1) 1 (if (15 : Int) ≤ along (-1) 1 (0, 2) then _ else 0)) = _
      rw [case_no (by decide)]
      rfl
    have b : place (strips [gap m] ++ []) (-8, 15) = (-6 - 2 * (m : Int), 13 + 2 * (m : Int)) := by
      show plus (-8, 15) (periods (-1) 1 (if (15 : Int) ≤ along (-1) 1 (-8, 15) then ((m : Int) - 1) * (1 : Nat) else 0)) = _
      rw [case_yes (by decide)]
      refine Prod.ext ?_ ?_
      · show -8 + 2 * (-1) * (((m : Int) - 1) * (1 : Nat)) = _
        omega
      · show 15 + 2 * 1 * (((m : Int) - 1) * (1 : Nat)) = _
        omega
    show [place _ _, place _ _] = _
    rw [a, b]
  rwa [e] at this

/-! ## A start for which the facts do not hold -/

/-- The square `(-8, 11)` lies behind the same strip, and it is new when the ant enters it at step 563. -/
theorem back_square : SquareFacts [(0, 2)] (-8, 11) [] 563 (-1) 1 (15 + 4 * (1 : Nat)) true := by
  refine ⟨by decide, one_first_near, fun z hz => absurd hz List.not_mem_nil, fun z hz => ?_⟩
  obtain rfl : z = (-8, 11) := by simpa using hz
  decide

/-- Seven steps later the ant is before the strip. -/
theorem back_comes : along (-1) 1 (run 570 (start [(0, 2), (-8, 11)])).pos < 15 := by
  have ok := back_checked
  rw [after_eq] at ok
  unfold backCheck at ok
  rw [Bool.and_eq_true] at ok
  have film : Filmed [(0, 2), (-8, 11)] 570 _ := filmed (paint_shows [(64, 66), (56, 75)] (by decide)) ok.1
  rw [film.pos 570 (Nat.le_refl _)]
  exact of_decide_eq_true ok.2

/-- **The facts do not hold** for `(0, 2)` and `(-8, 11)` with the same strip, whatever ends and first visits are given: after the second
square the ant does not stay behind the strip. -/
theorem no_facts (m : Nat) (halts : Nat → Halt) (seen : Nat → Nat) : ¬Facts [(0, 2), (-8, 11)] halts seen [gap m] [] := by
  intro facts
  have free := facts.free (gap m) (by simp)
  obtain ⟨q, hq, square⟩ := free.square
  obtain rfl : (-8, 11) = q := by simpa [gap] using hq
  have first : First (start [(0, 2)]) (-8, 11) (seen 1) := square.first
  have early : seen 1 ≤ 563 := by
    refine Nat.le_of_not_lt fun late => ?_
    exact first.2 563 late one_first_near.1
  have stays : SideFacts [(0, 2), (-8, 11)] (halts 2) (seen 1) (-1) 1 (oldLine 15 1 m true) true :=
    free.stays 2 (by decide) (show 1 < 2 by decide)
  have valid : (halts 2).finish.Valid [(0, 2), (-8, 11)] := facts.ends 2 (by decide) (Or.inl rfl)
  have side : oldLine 15 1 m true ≤ along (-1) 1 (run 570 (start [(0, 2), (-8, 11)])).pos := stays.all valid 570 (by omega)
  have low : 15 ≤ oldLine 15 1 m true := by
    unfold oldLine
    split <;> decide
  have := back_comes
  omega

end

end AntSurgery.Example
