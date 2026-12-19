-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Partitions.BarreseOrderedLevels
import D5.S3.Combinatorics.Partitions.BarreseSourceNormalization

private theorem gauss_bridge : ∀ a b : ℕ,
    BarreseOrderedLevelCount.gauss a b =
      D5.S3.Combinatorics.CylindricPartition.LiUncuDefs.gauss a b
  | _, 0 => by
    rw [BarreseOrderedLevelCount.gauss, D5.S3.Combinatorics.CylindricPartition.LiUncuDefs.gauss]
  | 0, _ + 1 => by
    rw [BarreseOrderedLevelCount.gauss, D5.S3.Combinatorics.CylindricPartition.LiUncuDefs.gauss]
  | a + 1, b + 1 => by
    rw [BarreseOrderedLevelCount.gauss, D5.S3.Combinatorics.CylindricPartition.LiUncuDefs.gauss,
      gauss_bridge a (b + 1), gauss_bridge a b]

private theorem transition_bridge (r U a : ℕ) (u v : Fin (U + 1)) :
    BarreseOrderedLevelCount.transition r U a u v =
      D5.S3.Combinatorics.Partitions.FerrersLevelTransfer.transition r U a u v := by
  unfold BarreseOrderedLevelCount.transition
    D5.S3.Combinatorics.Partitions.FerrersLevelTransfer.transition
  rw [gauss_bridge]

private theorem count_bridge (r U : ℕ) (as : List ℕ) (u : Fin (U + 1)) :
    BarreseOrderedLevelCount.count r U as u =
      D5.S3.Combinatorics.Partitions.FerrersLevelCounting.count r U as u := by
  induction as generalizing u with
  | nil =>
    rw [BarreseOrderedLevelCount.count, D5.S3.Combinatorics.Partitions.FerrersLevelCounting.count]
  | cons a as ih =>
    rw [BarreseOrderedLevelCount.count, D5.S3.Combinatorics.Partitions.FerrersLevelCounting.count]
    apply Finset.sum_congr rfl
    intro v _
    rw [transition_bridge, ih]

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro m n hm _hn l
    rw [count_bridge]
    exact D5.S3.Combinatorics.Partitions.BarreseOrderedLevels.source2023_count m n hm l
  · intro m hm c
    rw [count_bridge]
    exact D5.S3.Combinatorics.Partitions.BarreseSourceNormalization.lOperator_count m hm c
