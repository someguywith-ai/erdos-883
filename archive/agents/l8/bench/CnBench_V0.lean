import Erdos883.CnBench2
open Erdos883 Erdos883.Cn
theorem x : runG (fun _ _ _ _ _ _ => true) = true := by decide +kernel
