import Erdos883.SieveW
open Erdos883.Sieve Finset
example : ¬ Split 140316 9 := by decide +kernel
example : 140316 < ∏ i ∈ range 6, L i := by decide +kernel
