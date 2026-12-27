module

public import AntSurgery.Zones
import all AntSurgery.Zones
import AntSurgery.Walk

/-!
# What a child takes over

A zone that is clean for the walk `a` is kept by a walk `b` that makes the same steps up to the step `T` and then goes its own
way (`lem:child`). In the article `a` is the walk of `P`, `b` that of `P` with a new square `q`, and `T` the first step on `q`.
At the step `T` the ant must be more than 13 values away from the zone, and from there on the zone must be clean for `b`, taken as
a walk of its own, for example because the ant does not come there any more.

The proof: from a step on the zone the ant climbs or falls by at most 13 values in the next 104 steps, because they repeat the
turns of the highway. So the step `T` is not among them, and the 209 steps around a step on the zone lie before `T`
completely or, for the walk that begins with `T`, after it.
-/

namespace AntSurgery

open Walk CutProof Sides Trail

/-- In the 104 steps after a step on a clean value the ant does not get more than 13 values away. -/
theorem stays_near {a : World} {s t c : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (clean : CleanAlong a s t c)
    {n T : Nat} (on : along s t (run n a).pos = c) (le : n ≤ T) (ge : T ≤ n + 104) :
    c - 13 ≤ along s t (run T a).pos ∧ along s t (run T a).pos ≤ c + 13 := by
  obtain ⟨σ, inner, falls⟩ := falls_of_clean clean on
  have one := falls n T (by omega) le (by omega)
  have two := falls T (n + 104) (by omega) ge (by omega)
  have move : along s t (2 * s * σ, 2 * t * σ) = 4 * σ := along_jump hs ht σ
  rw [inner.same n (by omega) (by omega), along_plus, move, on] at two
  rw [on] at one
  rcases inner.sign with rfl | rfl <;> omega

/-- Two walks that make the same steps up to `T` have the same lists up to there. -/
theorem same_lists {a b : World} {T : Nat} (same : ∀ n, n ≤ T → (run n b).pos = (run n a).pos ∧ (run n b).dir = (run n a).dir)
    (s t v : Int) {n : Nat} (hn : n ≤ T) : crossingsAlong b s t v n = crossingsAlong a s t v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one := same n (by omega)
    have two := same (n + 1) hn
    have cross : CrossesAlong b s t v n ↔ CrossesAlong a s t v n := by
      unfold CrossesAlong
      rw [one.1, two.1]
    rw [list_succ, list_succ, ih (by omega), one.1, two.2]
    by_cases c : CrossesAlong a s t v n
    · rw [case_yes c, case_yes (cross.mpr c)]
    · rw [case_no c, case_no fun h => c (cross.mp h)]

public section

/-- **A zone is passed on** (`lem:child`). The walks `a` and `b` make the same steps up to `T`, the values `lo, …, hi` are clean for
`a` and, from step `T` on, for `b`, and at step `T` the ant is more than 13 values away from them. Then they are clean for `b`. -/
theorem clean_child (a b : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int) (T : Nat)
    (same : ∀ n, n ≤ T → (run n b).pos = (run n a).pos ∧ (run n b).dir = (run n a).dir)
    (zone : ∀ c, lo ≤ c → c ≤ hi → CleanAlong a s t c) (later : ∀ c, lo ≤ c → c ≤ hi → CleanAlong (run T b) s t c)
    (far : hi + 13 < along s t (run T a).pos ∨ along s t (run T a).pos + 13 < lo) :
    ∀ c, lo ≤ c → c ≤ hi → CleanAlong b s t c := by
  intro c low high n on
  by_cases h : T ≤ n
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [run_add] at on
    obtain ⟨late, p, q, axis, dirs⟩ := later c low high d on
    refine ⟨by omega, p, q, axis, fun e he => ?_⟩
    rw [show T + d - 104 + e + 1 = T + (d - 104 + e + 1) by omega, run_add]
    exact dirs e he
  · have on' : along s t (run n a).pos = c := by rw [← (same n (by omega)).1]; exact on
    have after : n + 104 < T := by
      refine Nat.lt_of_not_le fun g => ?_
      have := stays_near hs ht (zone c low high) on' (by omega) g
      omega
    obtain ⟨late, p, q, axis, dirs⟩ := zone c low high n on'
    exact ⟨late, p, q, axis, fun e he => (same _ (by omega)).2.trans (dirs e he)⟩

/-- **The new square is met at a step of equal count** (`lem:child`, second part). Only the walk `a` has to be clean on the zone. -/
theorem even_child (a b : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int) (T : Nat)
    (same : ∀ n, n ≤ T → (run n b).pos = (run n a).pos ∧ (run n b).dir = (run n a).dir)
    (zone : ∀ c, lo ≤ c → c ≤ hi → CleanAlong a s t c) (wide : lo + 4 ≤ hi)
    (far : hi + 13 < along s t (run T a).pos ∨ along s t (run T a).pos + 13 < lo) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) :
    crossingsAlong b s t w T = crossingsAlong b s t (w + 4 * k) T := by
  rw [same_lists same s t w (Nat.le_refl T), same_lists same s t _ (Nat.le_refl T)]
  have after : ∀ c n, lo ≤ c → c ≤ hi → along s t (run n a).pos = c → n ≤ T → n + 104 < T := by
    intro c n l h on le
    refine Nat.lt_of_not_le fun g => ?_
    have := stays_near hs ht (zone c l h) on le g
    omega
  refine same_chain hs ht (fun c h h' => repeats_of_clean (zone c h h')) k low high wide fun v lo' hi' i j link => ?_
  obtain ⟨cross, cross', _, kind⟩ := link
  obtain ⟨e, he, on⟩ : ∃ e, (e = i ∨ e = i + 1) ∧ along s t (run e a).pos = v := by
    rcases ends_of hs ht cross with g | g
    · exact ⟨i + 1, Or.inr rfl, g.2⟩
    · exact ⟨i, Or.inl rfl, g.1⟩
  obtain ⟨f, hf, on'⟩ : ∃ f, (f = j ∨ f = j + 1) ∧ along s t (run f a).pos = v + 3 := by
    rcases ends_of hs ht cross' with g | g
    · exact ⟨j, Or.inl rfl, by omega⟩
    · exact ⟨j + 1, Or.inr rfl, by omega⟩
  have one := after v e (by omega) (by omega) on
  have two := after (v + 3) f (by omega) (by omega) on'
  rcases kind with ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;> omega

end

end AntSurgery
