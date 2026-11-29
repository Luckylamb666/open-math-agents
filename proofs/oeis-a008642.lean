import OMAStatements.S_oeis_a008642

open Finset OMA.S_oeis_a008642

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a008642.main) := by
  classical
  intro H
  obtain ⟨K, hK⟩ := H 3
  let k := max K 1
  have hk : 1 ≤ k := le_max_right _ _
  let n := 4 * k + 8 + 3
  let O := Nat.Partition.odds n
  have h1 (m : Multiset ℕ) : 1 ≤ orders m :=
    card_pos.mpr ⟨_, List.mem_toFinset.mpr (List.mem_permutations'.mpr .rfl)⟩
  have h2 {a b : ℕ} (hab : a ≠ b) : 2 ≤ orders (([a, b] : List ℕ) : Multiset ℕ) := by
    let m : Multiset ℕ := ([a, b] : List ℕ)
    have hp : List.Perm [a, b] (m.sort (· ≤ ·)) := Multiset.coe_eq_coe.mp (Multiset.sort_eq ..).symm
    have hs : ({[a, b], [b, a]} : Finset (List ℕ)) ⊆ (m.sort (· ≤ ·)).permutations'.toFinset := by
      intro l hl; simp only [mem_insert, mem_singleton] at hl
      exact List.mem_toFinset.mpr (List.mem_permutations'.mpr
        (hl.elim (· ▸ hp) (· ▸ (List.Perm.swap a b []).trans hp)))
    have hne : ([a, b] : List ℕ) ≠ [b, a] := fun e => hab (by simpa using congrArg List.head? e)
    simpa [orders, m, hne] using card_le_card hs
  let a := 2 * k + 3; let b := 2 * k + 5; let c := 2 * k + 7
  let p : n.Partition := ⟨([a, b, 3] : List ℕ), by simp [a, b], by simp [a, b, n]; omega⟩
  let q : n.Partition := ⟨([a, b, 1, 1, 1] : List ℕ), by simp [a, b], by simp [a, b, n]; omega⟩
  let r : n.Partition := ⟨([a, c, 1] : List ℕ), by simp [a, c], by simp [a, c, n]; omega⟩
  let s : Finset n.Partition := {p, q, r}
  have hsub : s ⊆ O := by
    intro x hx; simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [O, Nat.Partition.odds, Nat.Partition.restricted, p, q, r, a, b, c, Nat.even_iff] <;> omega
  have hord : ∀ x ∈ s, 2 ≤ orders (largeParts k x) := by
    intro x hx; simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [largeParts, p, show 2 * k + 1 < a by omega, show 2 * k + 1 < b by omega, show ¬ 2 * k + 1 < 3 by omega] using h2 (show a ≠ b by omega)
    · simpa [largeParts, q, show 2 * k + 1 < a by omega, show 2 * k + 1 < b by omega, show ¬ 2 * k + 1 < 1 by omega] using h2 (show a ≠ b by omega)
    · simpa [largeParts, r, show 2 * k + 1 < a by omega, show 2 * k + 1 < c by omega, show ¬ 2 * k + 1 < 1 by omega] using h2 (show a ≠ c by omega)
  have hcard : s.card = 3 := by
    have hpq : p ≠ q := fun e => by have := congrArg (fun x : n.Partition => x.parts.card) e; simp [p, q] at this
    have hqr : q ≠ r := fun e => by have := congrArg (fun x : n.Partition => x.parts.card) e; simp [q, r] at this
    have hpr : p ≠ r := fun e => by
      have : c ∈ r.parts := by simp [r]
      rw [← e] at this; simp [p, a, b, c] at this
    simp [s, hpq, hqr, hpr]
  have hsum : 3 ≤ ∑ x ∈ O, (orders (largeParts k x) - 1) :=
    calc 3 = ∑ _ ∈ s, 1 := by simp [hcard]
      _ ≤ ∑ x ∈ s, (orders (largeParts k x) - 1) := sum_le_sum fun x hx => by have := hord x hx; omega
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hadd : ∑ x ∈ O, (orders (largeParts k x) - 1) + O.card = restrictedCount k n := by
    rw [← mul_one O.card, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (h1 _)
  have heq := hK k (le_max_left _ _)
  have hEuler : O.card = (Nat.Partition.distincts n).card := Nat.Partition.card_odds_eq_card_distincts n
  change restrictedCount k n - (Nat.Partition.distincts n).card = 2 at heq
  omega