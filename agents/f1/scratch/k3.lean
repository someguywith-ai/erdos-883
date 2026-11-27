import Erdos883.MidBox
example : List.merge [1,4,6,9] [2,3,7] (fun a b => decide (a ≤ b)) = [1,2,3,4,6,7,9] := by decide +kernel
#check @List.merge_perm_append
#check @List.Perm.filter
#check @List.takeWhile_append_dropWhile
