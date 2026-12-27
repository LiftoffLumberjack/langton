/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic

/-!
# The fold for square spirals

A double lap is longer than its predecessor. Fold each of its four sides inward by
four squares, leaving a central strip fixed in either coordinate. The same turn can
then stand for several reads on the longer lap. To specify those reads we use a
`LangtonAnt.Fold.Track`, a product of two arithmetic progressions with moving endpoints.

The induction by folding is due to Benjamin Gundersen (Hexagon 2612.04270).
Here the unit is four, as in offroad-ant's double laps. A track is checked at its initial
endpoints, with a condition on each velocity that keeps the check valid at every lap.
-/

@[expose] public section

namespace LangtonAnt

/-- Two half-open bands cutting the grid into a centre, four sides and four corners.
The lower endpoint belongs to each band and the upper endpoint does not. -/
structure Fold where
  /-- First fixed column. -/
  xLo : ℤ
  /-- First column shifted west. -/
  xHi : ℤ
  /-- First fixed row. -/
  yLo : ℤ
  /-- First row shifted south. -/
  yHi : ℤ

namespace Fold

/-- Move a coordinate outside the band by four squares towards the band. -/
def axis (lo hi x : ℤ) : ℤ :=
  if x < lo then x + 4 else if hi ≤ x then x - 4 else x

/-- Fold the plane along the two central bands. -/
def apply (f : Fold) (z : Square) : Square :=
  (axis f.xLo f.xHi z.1, axis f.yLo f.yHi z.2)

/-- Both bands are at least four squares wide. -/
def valid (f : Fold) : Bool :=
  decide (f.xLo + 4 ≤ f.xHi ∧ f.yLo + 4 ≤ f.yHi)

/-- Every square in the intersection of the bands is fixed. -/
theorem apply_eq_self {f : Fold} {z : Square}
    (hx : f.xLo ≤ z.1 ∧ z.1 < f.xHi) (hy : f.yLo ≤ z.2 ∧ z.2 < f.yHi) :
    f.apply z = z := by
  apply Prod.ext <;> simp only [apply, axis] <;> split <;> omega

/-- The arithmetic rectangle of one letter in a growing family of double laps.
On each axis both endpoints have linear motion. A static side has zero velocity. -/
structure Track where
  /-- Lower left endpoint at lap zero. -/
  fromLo : Square
  /-- Upper right endpoint at lap zero, inclusive. -/
  fromHi : Square
  /-- Displacement of the lower left endpoint per lap. -/
  rateLo : Square
  /-- Displacement of the upper right endpoint per lap. -/
  rateHi : Square

namespace Track

/-- Membership of a square in the step-four rectangle at lap `m`. -/
def contains (l : Track) (m : ℕ) (z : Square) : Bool :=
  decide ((l.fromLo.1 + (m : ℤ) * l.rateLo.1 ≤ z.1 ∧ (z.1 - l.fromLo.1) % 4 = 0) ∧
    (z.1 ≤ l.fromHi.1 + (m : ℤ) * l.rateHi.1 ∧ (z.1 - l.fromHi.1) % 4 = 0) ∧
    (l.fromLo.2 + (m : ℤ) * l.rateLo.2 ≤ z.2 ∧ (z.2 - l.fromLo.2) % 4 = 0) ∧
    (z.2 ≤ l.fromHi.2 + (m : ℤ) * l.rateHi.2 ∧ (z.2 - l.fromHi.2) % 4 = 0))

/-- Check the fold widths and the four endpoint velocities of a single letter. -/
def check (l : Track) (f : Fold) : Bool :=
  let low := fun (lo hi a v : ℤ) =>
    (v = -4 ∧ a < lo + 4) ∨ (v = 0 ∧ lo + 4 ≤ a ∧ a < hi) ∨ (v = 4 ∧ hi ≤ a)
  let high := fun (lo hi a v : ℤ) =>
    (v = -4 ∧ a < lo) ∨ (v = 0 ∧ lo ≤ a ∧ a < hi - 4) ∨ (v = 4 ∧ hi - 4 ≤ a)
  f.valid && decide (low f.xLo f.xHi l.fromLo.1 l.rateLo.1 ∧
    low f.yLo f.yHi l.fromLo.2 l.rateLo.2 ∧
    high f.xLo f.xHi l.fromHi.1 l.rateHi.1 ∧
    high f.yLo f.yHi l.fromHi.2 l.rateHi.2)

private def low (lo hi a v : ℤ) : Prop :=
  (v = -4 ∧ a < lo + 4) ∨ (v = 0 ∧ lo + 4 ≤ a ∧ a < hi) ∨ (v = 4 ∧ hi ≤ a)

private def high (lo hi a v : ℤ) : Prop :=
  (v = -4 ∧ a < lo) ∨ (v = 0 ∧ lo ≤ a ∧ a < hi - 4) ∨ (v = 4 ∧ hi - 4 ≤ a)

private theorem low_cut {lo hi a v : ℤ} (h : low lo hi a v) (hw : lo + 4 ≤ hi)
    (m : ℕ) (z : ℤ) :
    (a + ((m + 1 : ℕ) : ℤ) * v ≤ z ∧ (z - a) % 4 = 0) ↔
      (a + (m : ℤ) * v ≤ axis lo hi z ∧ (axis lo hi z - a) % 4 = 0) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    simp only [axis, Int.mul_neg, Int.mul_zero] <;>
    split <;> omega

private theorem high_cut {lo hi a v : ℤ} (h : high lo hi a v) (hw : lo + 4 ≤ hi)
    (m : ℕ) (z : ℤ) :
    (z ≤ a + ((m + 1 : ℕ) : ℤ) * v ∧ (z - a) % 4 = 0) ↔
      (axis lo hi z ≤ a + (m : ℤ) * v ∧ (axis lo hi z - a) % 4 = 0) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    simp only [axis, Int.mul_neg, Int.mul_zero] <;>
    split <;> omega

/-- Every checked letter on a double lap has exactly the inverse image of
its earlier support, including on the two seams of the fold. -/
theorem contains_succ {l : Track} {f : Fold} (h : l.check f = true)
    (m : ℕ) (z : Square) :
    l.contains (m + 1) z = l.contains m (f.apply z) := by
  simp only [check, valid, Bool.and_eq_true, decide_eq_true_eq] at h
  change ((f.xLo + 4 ≤ f.xHi ∧ f.yLo + 4 ≤ f.yHi) ∧
    low f.xLo f.xHi l.fromLo.1 l.rateLo.1 ∧ low f.yLo f.yHi l.fromLo.2 l.rateLo.2 ∧
    high f.xLo f.xHi l.fromHi.1 l.rateHi.1 ∧ high f.yLo f.yHi l.fromHi.2 l.rateHi.2) at h
  obtain ⟨⟨hx, hy⟩, lx, ly, ux, uy⟩ := h
  apply Bool.eq_iff_iff.mpr
  simp only [contains, decide_eq_true_eq]
  simp only [apply, low_cut lx hx, low_cut ly hy,
    high_cut ux hx, high_cut uy hy]

end Track

namespace Track

/-- The arithmetic rectangle of an ant letter repeated along a straight wall.
The first position starts at `p` and advances by `v` per lap. Successive copies differ
by `d`. The last copy has index `a + k * m` on lap `m`, starting from index zero. -/
def along (p v d : Square) (a k : ℕ) : Track :=
  let lo := (if d.1 < 0 then d.1 else 0, if d.2 < 0 then d.2 else 0)
  let hi := (if d.1 < 0 then 0 else d.1, if d.2 < 0 then 0 else d.2)
  let bound := fun (q : Square) (n : ℕ) (u : Square) =>
    (q.1 + (n : ℤ) * u.1, q.2 + (n : ℤ) * u.2)
  ⟨bound p a lo, bound p a hi, bound v k lo, bound v k hi⟩

/-- A track along a directed wall describes exactly the translates of a single letter.
A zero displacement admits a single position, as at a joint between walls. -/
theorem contains_along (p v d : Square) (a k m : ℕ) (z : Square)
    (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0)
    (hd : d = (4, 0) ∨ d = (-4, 0) ∨ d = (0, 4) ∨ d = (0, -4) ∨ d = (0, 0)) :
    (along p v d a k).contains m z = true ↔ ∃ i ≤ a + k * m,
      z = (p.1 + (m : ℤ) * v.1 + (i : ℤ) * d.1,
        p.2 + (m : ℤ) * v.2 + (i : ℤ) * d.2) := by
  have hx : ((m : ℤ) * v.1) % 4 = 0 := by rw [Int.mul_emod, hv.1]; simp
  have hy : ((m : ℤ) * v.2) % 4 = 0 := by rw [Int.mul_emod, hv.2]; simp
  have hmk : (m : ℤ) * (k : ℤ) = ((k * m : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Int.mul_comm]
  obtain ⟨r, hr⟩ : ∃ t : ℤ, (m : ℤ) * v.1 = t * 4 := ⟨((m : ℤ) * v.1) / 4, by omega⟩
  obtain ⟨s, hs⟩ : ∃ t : ℤ, (m : ℤ) * v.2 = t * 4 := ⟨((m : ℤ) * v.2) / 4, by omega⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    simp only [contains, along, decide_eq_true_eq, Prod.ext_iff,
      show ((4 : ℤ) < 0) = False by decide, show ((0 : ℤ) < 0) = False by decide,
      show ((-4 : ℤ) < 0) = True by decide, ↓reduceIte,
      Int.mul_neg, Int.mul_zero, Int.mul_add, ← Int.mul_assoc, hmk, Int.add_zero, hr, hs]
  · constructor
    · intro h
      exact ⟨((z.1 - p.1 - r * 4) / 4).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  · constructor
    · intro h
      exact ⟨((p.1 + r * 4 - z.1) / 4).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  · constructor
    · intro h
      exact ⟨((z.2 - p.2 - s * 4) / 4).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  · constructor
    · intro h
      exact ⟨((p.2 + s * 4 - z.2) / 4).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  · constructor
    · intro h
      exact ⟨0, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega

end Track

end Fold

end LangtonAnt
