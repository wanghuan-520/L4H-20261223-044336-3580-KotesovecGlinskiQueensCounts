import Rows14Part0
import Rows14Part1
import Rows14Part2
import Rows14Part3
import Rows14Part4
import Rows14Part5
import Rows14Part6
import Rows14Part7
import Rows14Part8
import Rows14Part9
import Rows14Part10
import Rows14Part11
import Rows14Part12

namespace QueenWitnesses

def wins14 : List ℕ := part14_0 ++ part14_1 ++ part14_2 ++ part14_3 ++ part14_4 ++ part14_5 ++ part14_6 ++ part14_7 ++ part14_8 ++ part14_9 ++ part14_10 ++ part14_11 ++ part14_12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem nodup14 : wins14.Nodup := increasing_nodup (by decide +kernel)

theorem verify14 : wins14.all (fun w => decide (ValidRows 14 w)) = true := by
  simp only [wins14, List.all_append, valid_part14_0, valid_part14_1, valid_part14_2, valid_part14_3, valid_part14_4, valid_part14_5, valid_part14_6, valid_part14_7, valid_part14_8, valid_part14_9, valid_part14_10, valid_part14_11, valid_part14_12, Bool.and_self]

theorem lower14 : 1596 ≤ glinskiCount 14 := by
  have claim := rows_lower 14 (by decide) wins14 nodup14
    (fun w hw => of_decide_eq_true (List.all_eq_true.mp verify14 w hw))
  have cardinality : wins14.length = 798 := by decide +kernel
  simpa [cardinality] using claim

#print axioms lower14

end QueenWitnesses
