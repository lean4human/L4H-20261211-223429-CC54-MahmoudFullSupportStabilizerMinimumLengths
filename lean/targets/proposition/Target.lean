import Mathlib

def wishpool_target_prop : Prop :=
  ∃ minimumLengths : ℕ → ℕ × ℕ,
    Computable minimumLengths ∧
    ∀ (p degree : ℕ) (prime : Nat.Prime p), 0 < degree →
      letI : Fact (Nat.Prime p) := ⟨prime⟩
      let K := GaloisField p degree
      let Alphabet := K × K
      let Word := fun n : ℕ => Fin n → Alphabet
      let alternating := fun (u v : Alphabet) => u.1 * v.2 - v.1 * u.2
      let trace := fun (a : K) => (Finset.range degree).sum (fun j => a ^ (p ^ j))
      let admissible := fun (n : ℕ) (C : AddSubgroup (Word n)) =>
        (∀ u v : C,
          trace ((Finset.univ : Finset (Fin n)).sum
            (fun i => alternating (u.val i) (v.val i))) = 0) ∧
        (∀ i : Fin n, ∃ u : C, u.val i ≠ 0)
      let weight := fun (n : ℕ) (u : Word n) =>
        Nat.card {i : Fin n // u i ≠ 0}
      let preservesWeight := fun (n : ℕ) (C D : AddSubgroup (Word n)) (f : C ≃+ D) =>
        ∀ u : C, weight n (f u).val = weight n u.val
      let symplectic := fun (t : Alphabet ≃ₗ[K] Alphabet) =>
        ∀ u v : Alphabet, alternating (t u) (t v) = alternating u v
      let action := fun (n : ℕ) (π : Fin n ≃ Fin n)
          (t : Fin n → (Alphabet ≃ₗ[K] Alphabet)) (u : Word n) (i : Fin n) =>
        t i (u (π.symm i))
      let isometryLengths : Set ℕ := {n | 0 < n ∧
        ∃ C D : AddSubgroup (Word n), admissible n C ∧ admissible n D ∧
          ∃ f : C ≃+ D, preservesWeight n C D f ∧
            ¬ ∃ (π : Fin n ≃ Fin n) (t : Fin n → (Alphabet ≃ₗ[K] Alphabet)),
              (∀ i, symplectic (t i)) ∧
              (∀ u : C, action n π t u.val = (f u).val)}
      let pairLengths : Set ℕ := {n | 0 < n ∧
        ∃ C D : AddSubgroup (Word n), admissible n C ∧ admissible n D ∧
          (∃ f : C ≃+ D, preservesWeight n C D f) ∧
          ¬ ∃ (π : Fin n ≃ Fin n) (t : Fin n → (Alphabet ≃ₗ[K] Alphabet)),
            (∀ i, symplectic (t i)) ∧
            Set.image (action n π t) (C : Set (Word n)) = (D : Set (Word n))}
      IsLeast isometryLengths (minimumLengths (p ^ degree)).1 ∧
        IsLeast pairLengths (minimumLengths (p ^ degree)).2
