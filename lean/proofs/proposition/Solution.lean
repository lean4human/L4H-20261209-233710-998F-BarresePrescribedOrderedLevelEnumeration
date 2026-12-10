-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Partitions.BarreseOrderedLevels
import D5.S3.Combinatorics.Partitions.BarreseSourceNormalization

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro m n hm _hn l
    exact D5.S3.Combinatorics.Partitions.BarreseOrderedLevels.source2023_count m n hm l
  · intro m hm c
    exact D5.S3.Combinatorics.Partitions.BarreseSourceNormalization.lOperator_count m hm c
