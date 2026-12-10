-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.EndpointShuffleSupport

open D5.S1.Words.EndpointShuffleSupport
open D5.S1.Words.Complexity.ExactDecks.UpperBound.OverlapInfiltration

private theorem a193020Shuffles_eq (left right : List Bool) :
    a193020Shuffles left right = ordinaryShuffles left right := by
  cases left with
  | nil => simp [a193020Shuffles, ordinaryShuffles]
  | cons a left =>
    cases right with
    | nil => simp [a193020Shuffles, ordinaryShuffles]
    | cons b right =>
      simp only [a193020Shuffles, ordinaryShuffles,
        a193020Shuffles_eq left (b :: right), a193020Shuffles_eq (a :: left) right]
termination_by left.length + right.length
decreasing_by all_goals (simp_wf <;> omega)

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, a193020Count, distinctSelfShuffleCount,
    a193020Shuffles_eq, a193020BinaryWord, binaryWord] using
    D5.S1.Words.EndpointShuffleSupport.result
