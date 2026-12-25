import Lower13Part0
import Lower13Part1
import Lower13Part2
import Lower13Part3
import Lower13Part4
import Lower13Part5
import Lower13Part6
import Lower13Part7
import Lower13Part8
import Lower13Part9
import Lower13Part10
import Lower13Part11
import Lower13Part12
import Lower13Part13
import Lower13Part14
import Lower13Part15
import Lower13Part16
import Lower13Part17
import Lower13Part18
import Lower13Part19
import Lower13Part20
import Lower13Part21
import Lower13Part22
import Lower13Part23
import Lower13Part24
import Lower13Part25
import Lower13Part26
import Lower13Part27

namespace QueenWitnesses

def wins13 : List ℕ := part13_0 ++ part13_1 ++ part13_2 ++ part13_3 ++ part13_4 ++ part13_5 ++ part13_6 ++ part13_7 ++ part13_8 ++ part13_9 ++ part13_10 ++ part13_11 ++ part13_12 ++ part13_13 ++ part13_14 ++ part13_15 ++ part13_16 ++ part13_17 ++ part13_18 ++ part13_19 ++ part13_20 ++ part13_21 ++ part13_22 ++ part13_23 ++ part13_24 ++ part13_25 ++ part13_26 ++ part13_27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem nodup13 : wins13.Nodup := by decide +kernel

theorem verify13 : wins13.all (fun w => decide (Valid 13 w)) = true := by
  simp only [wins13, List.all_append, valid_part13_0, valid_part13_1, valid_part13_2, valid_part13_3, valid_part13_4, valid_part13_5, valid_part13_6, valid_part13_7, valid_part13_8, valid_part13_9, valid_part13_10, valid_part13_11, valid_part13_12, valid_part13_13, valid_part13_14, valid_part13_15, valid_part13_16, valid_part13_17, valid_part13_18, valid_part13_19, valid_part13_20, valid_part13_21, valid_part13_22, valid_part13_23, valid_part13_24, valid_part13_25, valid_part13_26, valid_part13_27, Bool.and_self]

theorem lower13 : 332 ≤ glinskiCount 13 := by
  have claim := lower 13 wins13 nodup13
    (fun w hw => of_decide_eq_true (List.all_eq_true.mp verify13 w hw))
  have cardinality : wins13.length = 332 := by decide +kernel
  simpa only [cardinality] using claim

#print axioms lower13

end QueenWitnesses
