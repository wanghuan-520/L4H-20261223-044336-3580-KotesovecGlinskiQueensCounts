import Rows15Part0
import Rows15Part1
import Rows15Part2
import Rows15Part3
import Rows15Part4
import Rows15Part5
import Rows15Part6
import Rows15Part7
import Rows15Part8
import Rows15Part9
import Rows15Part10
import Rows15Part11
import Rows15Part12
import Rows15Part13
import Rows15Part14
import Rows15Part15
import Rows15Part16
import Rows15Part17
import Rows15Part18
import Rows15Part19
import Rows15Part20
import Rows15Part21
import Rows15Part22
import Rows15Part23
import Rows15Part24
import Rows15Part25
import Rows15Part26
import Rows15Part27
import Rows15Part28
import Rows15Part29
import Rows15Part30
import Rows15Part31
import Rows15Part32
import Rows15Part33
import Rows15Part34
import Rows15Part35
import Rows15Part36
import Rows15Part37
import Rows15Part38
import Rows15Part39
import Rows15Part40
import Rows15Part41
import Rows15Part42
import Rows15Part43
import Rows15Part44
import Rows15Part45
import Rows15Part46
import Rows15Part47
import Rows15Part48
import Rows15Part49
import Rows15Part50
import Rows15Part51
import Rows15Part52
import Rows15Part53
import Rows15Part54

namespace QueenWitnesses

def wins15 : List ℕ := part15_0 ++ part15_1 ++ part15_2 ++ part15_3 ++ part15_4 ++ part15_5 ++ part15_6 ++ part15_7 ++ part15_8 ++ part15_9 ++ part15_10 ++ part15_11 ++ part15_12 ++ part15_13 ++ part15_14 ++ part15_15 ++ part15_16 ++ part15_17 ++ part15_18 ++ part15_19 ++ part15_20 ++ part15_21 ++ part15_22 ++ part15_23 ++ part15_24 ++ part15_25 ++ part15_26 ++ part15_27 ++ part15_28 ++ part15_29 ++ part15_30 ++ part15_31 ++ part15_32 ++ part15_33 ++ part15_34 ++ part15_35 ++ part15_36 ++ part15_37 ++ part15_38 ++ part15_39 ++ part15_40 ++ part15_41 ++ part15_42 ++ part15_43 ++ part15_44 ++ part15_45 ++ part15_46 ++ part15_47 ++ part15_48 ++ part15_49 ++ part15_50 ++ part15_51 ++ part15_52 ++ part15_53 ++ part15_54

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem nodup15 : wins15.Nodup := increasing_nodup (by decide +kernel)

theorem verify15 : wins15.all (fun w => decide (FastRowsOK 15 w)) = true := by
  simp only [wins15, List.all_append, valid_part15_0, valid_part15_1, valid_part15_2, valid_part15_3, valid_part15_4, valid_part15_5, valid_part15_6, valid_part15_7, valid_part15_8, valid_part15_9, valid_part15_10, valid_part15_11, valid_part15_12, valid_part15_13, valid_part15_14, valid_part15_15, valid_part15_16, valid_part15_17, valid_part15_18, valid_part15_19, valid_part15_20, valid_part15_21, valid_part15_22, valid_part15_23, valid_part15_24, valid_part15_25, valid_part15_26, valid_part15_27, valid_part15_28, valid_part15_29, valid_part15_30, valid_part15_31, valid_part15_32, valid_part15_33, valid_part15_34, valid_part15_35, valid_part15_36, valid_part15_37, valid_part15_38, valid_part15_39, valid_part15_40, valid_part15_41, valid_part15_42, valid_part15_43, valid_part15_44, valid_part15_45, valid_part15_46, valid_part15_47, valid_part15_48, valid_part15_49, valid_part15_50, valid_part15_51, valid_part15_52, valid_part15_53, valid_part15_54, Bool.and_self]

theorem lower15 : 6972 ≤ glinskiCount 15 := by
  have claim := fast_rows_lower 15 (by decide) wins15 nodup15
    (fun w hw => of_decide_eq_true (List.all_eq_true.mp verify15 w hw))
  have cardinality : wins15.length = 3486 := by decide +kernel
  simpa [cardinality] using claim

#print axioms lower15

end QueenWitnesses
