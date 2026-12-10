import Mathlib

/-- Enumerate order-preserving interleavings of two binary words. -/
def a193020Shuffles : List Bool → List Bool → List (List Bool)
  | [], right => [right]
  | left, [] => [left]
  | a :: left, b :: right =>
      (a193020Shuffles left (b :: right)).map (List.cons a) ++
        (a193020Shuffles (a :: left) right).map (List.cons b)
termination_by left right => left.length + right.length
decreasing_by all_goals simp_wf

/-- The ordinary binary word for a positive integer, most significant digit first. -/
def a193020BinaryWord (n : Nat) : List Bool :=
  (Nat.digits 2 n).reverse.map (fun d => d == 1)

/-- Count each distinct output word once. -/
def a193020Count (n : Nat) : Nat :=
  ((a193020Shuffles (a193020BinaryWord n) (a193020BinaryWord n)).toFinset).card

/-- The eventual plus-one identity in OEIS A193020. -/
def wishpool_target_prop : Prop :=
  ∃ K : Nat, 1 ≤ K ∧ ∀ k : Nat, K ≤ k → a193020Count (2 ^ k + 1) = k ^ 2
