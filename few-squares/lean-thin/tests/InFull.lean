import ThinWalks

/-! `test_iff` once more, with `Thin`, `ThinTo`, `Apart`, `Left` and `Highway` written out. -/

open ThinWalks

example (K r : Nat) : test K r = true ↔ ∀ S : List (Int × Int), S.length ≤ K →
    (∀ t, ∀ L : List (Int × Int), (L.map fun z => z.1 + z.2).Nodup → (L.map fun z => z.1 - z.2).Nodup →
      (∀ z ∈ L, ∃ n, n < t ∧ (run n (start S)).pos = z) → L.length ≤ r) ∧
    (∃ T, ∀ i, reads (start S) (T + i) = reads (start []) (9977 + i)) := by
  rw [test_iff]
  constructor
  · exact fun h S few => ⟨fun t L a b left => (h S few).1 t L ⟨a, b⟩ left, (h S few).2⟩
  · exact fun h S few => ⟨fun t L apart left => (h S few).1 t L apart.1 apart.2 left, (h S few).2⟩
