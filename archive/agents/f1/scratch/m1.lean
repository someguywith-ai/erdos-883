import Erdos883.MidCerts.I04801
open Erdos883.Mid Erdos883.Asym.Box Erdos883.MidCerts.I04801
set_option maxRecDepth 100000
theorem one : boxCheckG (fastSlackI I) I mdl 3 0 0 12 (Kind.TU, 5, true) = true := by decide +kernel
