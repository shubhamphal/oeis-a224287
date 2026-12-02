module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Challenge definitions and theorems for OEIS A224287 (Billey--Pawlowski Conjecture 3)
-/

@[expose] public section

namespace OeisA224287

/-- The number of inversions of `w`, equal to the length of any reduced word for `w`. -/
def inversionCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The one-based adjacent transposition `sᵢ` swapping `i - 1` and `i` in `Fin n`. -/
def simpleTransposition (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : 0 < i ∧ i < n then
    Equiv.swap ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) h.2⟩ ⟨i, h.2⟩
  else 1

/-- Bottom-to-top, left-to-right column reading word of a semistandard Young tableau. -/
def columnWord {D : YoungDiagram} (T : SemistandardYoungTableau D) : List ℕ :=
  (List.range D.card).flatMap fun j =>
    (List.range (D.colLen j)).reverse.map fun i => T i j

/-- A semistandard Young tableau `T` is an Edelman--Greene tableau for `w` if its column reading
word is a reduced word for `w`. -/
def IsEdelmanGreene {n : ℕ} (w : Equiv.Perm (Fin n)) {D : YoungDiagram}
    (T : SemistandardYoungTableau D) : Prop :=
  let word := columnWord T
  word.length = inversionCount w ∧
    (∀ i ∈ word, 0 < i ∧ i < n) ∧
    (word.map (simpleTransposition n)).prod = w

/-- A permutation `w` is multiplicity-free if each shape `D` admits at most one Edelman--Greene
tableau for `w`. -/
def MultiplicityFree {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ D : YoungDiagram,
    Set.Subsingleton {T : SemistandardYoungTableau D | IsEdelmanGreene w T}

/-- Classical permutation pattern containment via an order embedding of positions. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, v i < v j ↔ w (f i) < w (f j)

/-- Direct sum `u ⊕ v` in `Equiv.Perm (Fin (m + n))` acting as `u` on `{0, …, m - 1}` and as
`v` shifted by `m` on `{m, …, m + n - 1}`. -/
def directSumPerm {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) where
  toFun x :=
    if h : x.1 < m then
      ⟨(u ⟨x.1, h⟩).1, Nat.lt_of_lt_of_le (u ⟨x.1, h⟩).2 (Nat.le_add_right m n)⟩
    else
      ⟨m + (v ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).1,
        Nat.add_lt_add_left (v ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).2 m⟩
  invFun x :=
    if h : x.1 < m then
      ⟨(u.symm ⟨x.1, h⟩).1, Nat.lt_of_lt_of_le (u.symm ⟨x.1, h⟩).2 (Nat.le_add_right m n)⟩
    else
      ⟨m + (v.symm ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).1,
        Nat.add_lt_add_left
          (v.symm ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).2 m⟩
  left_inv x := by
    ext; by_cases h : x.1 < m
    · simp [h, (u ⟨x.1, h⟩).2]
    · have hv : ¬ m + (v ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).1 < m :=
        Nat.not_lt.mpr (Nat.le_add_right m _)
      simp only [h, hv, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      exact Nat.add_sub_of_le (Nat.not_lt.mp h)
  right_inv x := by
    ext; by_cases h : x.1 < m
    · simp [h, (u.symm ⟨x.1, h⟩).2]
    · have hv : ¬ m + (v.symm ⟨x.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2⟩).1 < m :=
        Nat.not_lt.mpr (Nat.le_add_right m _)
      simp only [h, hv, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      exact Nat.add_sub_of_le (Nat.not_lt.mp h)

/-- Rectangular Grassmannian permutation of partition `(b^a)` in `Equiv.Perm (Fin (a + b))`. -/
def rectPerm (a b : ℕ) : Equiv.Perm (Fin (a + b)) where
  toFun x :=
    if hx : x.1 < a then ⟨x.1 + b, Nat.add_lt_add_right hx b⟩
    else ⟨x.1 - a, Nat.lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.2)
      (Nat.le_add_left b a)⟩
  invFun x :=
    if hx : x.1 < b then ⟨x.1 + a, by rw [Nat.add_comm]; exact Nat.add_lt_add_left hx a⟩
    else ⟨x.1 - b, Nat.lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx)
      (Nat.lt_of_lt_of_eq x.2 (Nat.add_comm a b))) (Nat.le_add_right a b)⟩
  left_inv x := by
    ext; by_cases h : x.1 < a
    · simp only [h, Nat.not_lt.mpr (Nat.le_add_left b x.1), ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [h, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) x.2, ↓reduceDIte,
        Nat.sub_add_cancel (Nat.not_lt.mp h)]
  right_inv x := by
    ext; by_cases h : x.1 < b
    · simp only [h, Nat.not_lt.mpr (Nat.le_add_left a x.1), ↓reduceDIte, Nat.add_sub_cancel]
    · have g : x.1 - b < a :=
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) (Nat.lt_of_lt_of_eq x.2 (Nat.add_comm a b))
      simp only [h, g, ↓reduceDIte, Nat.sub_add_cancel (Nat.not_lt.mp h)]

/-- Two-step fat-hook Grassmannian permutation of partition `((y₁ + y₂)^{x₂}, y₁^{x₁})` in
`Equiv.Perm (Fin (x₁ + x₂ + y₁ + y₂))`. -/
def fatHookPerm (x₁ x₂ y₁ y₂ : ℕ) : Equiv.Perm (Fin (x₁ + x₂ + y₁ + y₂)) where
  toFun x :=
    if h1 : x.1 < x₁ then ⟨x.1 + y₁, Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 y₁)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right x₁ x₂) y₁) (Nat.le_add_right _ y₂))⟩
    else if h2 : x.1 < x₁ + x₂ then
      ⟨x.1 + y₁ + y₂, Nat.add_lt_add_right (Nat.add_lt_add_right h2 y₁) y₂⟩
    else if h3 : x.1 < x₁ + x₂ + y₁ then ⟨x.1 - (x₁ + x₂), Nat.lt_of_lt_of_le
      (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h2) h3)
      (Nat.le_trans (Nat.le_add_left y₁ (x₁ + x₂)) (Nat.le_add_right _ y₂))⟩
    else ⟨x.1 - x₂, Nat.lt_of_le_of_lt (Nat.sub_le x.1 x₂) x.2⟩
  invFun x :=
    if h1 : x.1 < y₁ then ⟨x.1 + x₁ + x₂, Nat.lt_of_lt_of_le
      (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.add_lt_add_right h1 (x₁ + x₂)) (Nat.le_add_right (x₁ + x₂ + y₁) y₂)⟩
    else if h2 : x.1 < y₁ + x₁ then ⟨x.1 - y₁, Nat.lt_of_lt_of_le
      (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h1) h2) (Nat.le_trans (Nat.le_add_right x₁ x₂)
        (Nat.le_trans (Nat.le_add_right _ y₁) (Nat.le_add_right _ y₂)))⟩
    else if h3 : x.1 < y₁ + x₁ + y₂ then ⟨x.1 + x₂,
      by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.add_lt_add_right h3 x₂⟩
    else ⟨x.1 - (y₁ + y₂), Nat.lt_of_le_of_lt (Nat.sub_le x.1 (y₁ + y₂)) x.2⟩
  left_inv x := by
    ext; by_cases h1 : x.1 < x₁
    · have g2 : x.1 + y₁ < y₁ + x₁ := by rw [Nat.add_comm y₁ x₁]; exact Nat.add_lt_add_right h1 y₁
      simp only [h1, Nat.not_lt.mpr (Nat.le_add_left y₁ x.1), g2, ↓reduceDIte, Nat.add_sub_cancel]
    · by_cases h2 : x.1 < x₁ + x₂
      · have hle : y₁ + x₁ + y₂ ≤ x.1 + y₁ + y₂ := by
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            Nat.add_le_add_right (Nat.not_lt.mp h1) (y₁ + y₂)
        have g2 : ¬ x.1 + y₁ + y₂ < y₁ + x₁ :=
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ y₂) hle)
        have g1 : ¬ x.1 + y₁ + y₂ < y₁ :=
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right y₁ x₁) (Nat.not_lt.mp g2))
        simp only [h1, h2, g1, g2, Nat.not_lt.mpr hle, ↓reduceDIte]; rw [Nat.add_assoc]
        exact Nat.add_sub_cancel x.1 (y₁ + y₂)
      · by_cases h3 : x.1 < x₁ + x₂ + y₁
        · simp only [h1, h2, h3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h2) h3, ↓reduceDIte]
          rw [Nat.add_assoc]; exact Nat.sub_add_cancel (Nat.not_lt.mp h2)
        · have hx2 : x₂ ≤ x.1 := Nat.le_trans (Nat.le_add_left x₂ x₁) (Nat.not_lt.mp h2)
          have hge : y₁ + x₁ ≤ x.1 - x₂ := Nat.le_sub_of_add_le
            (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.not_lt.mp h3)
          have g1 : ¬ x.1 - x₂ < y₁ := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right y₁ x₁) hge)
          have g3 : x.1 - x₂ < y₁ + x₁ + y₂ := Nat.sub_lt_right_of_lt_add hx2
            (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using x.2)
          simp only [h1, h2, h3, g1, Nat.not_lt.mpr hge, g3, ↓reduceDIte, Nat.sub_add_cancel hx2]
  right_inv x := by
    ext; by_cases h1 : x.1 < y₁
    · have g2 : x₁ + x₂ ≤ x.1 + x₁ + x₂ := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.le_add_left (x₁ + x₂) x.1
      have g1 : ¬ x.1 + x₁ + x₂ < x₁ := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right x₁ x₂) g2)
      have g3 : x.1 + x₁ + x₂ < x₁ + x₂ + y₁ := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.add_lt_add_left h1 (x₁ + x₂)
      simp only [h1, g1, Nat.not_lt.mpr g2, g3, ↓reduceDIte]; rw [Nat.add_assoc]
      exact Nat.add_sub_cancel x.1 (x₁ + x₂)
    · by_cases h2 : x.1 < y₁ + x₁
      · simp only [h1, h2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h1) h2, ↓reduceDIte,
          Nat.sub_add_cancel (Nat.not_lt.mp h1)]
      · by_cases h3 : x.1 < y₁ + x₁ + y₂
        · have g3 : x₁ + x₂ + y₁ ≤ x.1 + x₂ := by
            simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
              Nat.add_le_add_right (Nat.not_lt.mp h2) x₂
          have g2 : x₁ + x₂ ≤ x.1 + x₂ := Nat.le_trans (Nat.le_add_right _ y₁) g3
          have g1 : ¬ x.1 + x₂ < x₁ := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right x₁ x₂) g2)
          simp only [h1, h2, h3, g1, Nat.not_lt.mpr g2, Nat.not_lt.mpr g3, ↓reduceDIte,
            Nat.add_sub_cancel]
        · have hge : x₁ + (y₁ + y₂) ≤ x.1 := by
            simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.not_lt.mp h3
          have hy : y₁ + y₂ ≤ x.1 := Nat.le_trans (Nat.le_add_left _ x₁) hge
          have g1 : ¬ x.1 - (y₁ + y₂) < x₁ := Nat.not_lt.mpr (Nat.le_sub_of_add_le hge)
          have g2 : x.1 - (y₁ + y₂) < x₁ + x₂ :=
            Nat.sub_lt_right_of_lt_add hy (Nat.lt_of_lt_of_eq x.2 (Nat.add_assoc _ y₁ y₂))
          simp only [h1, h2, h3, g1, g2, ↓reduceDIte]; rw [Nat.add_assoc]
          exact Nat.sub_add_cancel hy

/-- Disproof of Conjecture 3 of Billey and Pawlowski (2014) and the OEIS A224287 conjecture. -/
theorem oeis_a224287 :
    ¬ ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      MultiplicityFree w ↔
        ∀ (k : ℕ), k ≤ 11 → ∀ v : Equiv.Perm (Fin k),
          ContainsPattern w v → MultiplicityFree v := by
  sorry

/-- Existence of a non-multiplicity-free permutation in `S₁₄` all of whose patterns in `S_k`
(`k ≤ 13`) are multiplicity-free. -/
theorem exists_minimal_non_multiplicityFree_14 :
    ∃ w : Equiv.Perm (Fin 14),
      ¬ MultiplicityFree w ∧
        ∀ (k : ℕ), k ≤ 13 → ∀ v : Equiv.Perm (Fin k),
          ContainsPattern w v → MultiplicityFree v := by
  sorry

/-- Edelman--Greene multiplicity-freeness criterion for `rectPerm a b ⊕ fatHookPerm x₁ x₂ y₁ y₂`. -/
theorem multiplicityFree_rect_directSum_fatHook_iff (a b x₁ x₂ y₁ y₂ : ℕ) :
    MultiplicityFree (directSumPerm (rectPerm a b) (fatHookPerm x₁ x₂ y₁ y₂)) ↔
      a ≤ 2 ∨ b ≤ 2 ∨ x₁ ≤ 1 ∨ x₂ ≤ 1 ∨ y₁ ≤ 1 ∨ y₂ ≤ 1 := by
  sorry

end OeisA224287

end
