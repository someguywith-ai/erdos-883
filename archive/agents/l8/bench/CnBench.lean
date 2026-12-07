import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn
set_option profiler true
set_option profiler.threshold 50
theorem b1 : checkSufB (cntNC (lEv 595)) (tget N0595.C.ev) N0595.C.uL 0 = true := by decide +kernel
theorem b2 : checkSufB (cntNC (lT 595)) (tget N0595.C.tt) N0595.C.uL 0 = true := by decide +kernel
theorem b3 : checkSufB (cntNC (lE 595)) (tget N0595.C.eu) N0595.C.uL 0 = true := by decide +kernel
theorem b4 : checkSufB (ncL 595) (tget N0595.C.nu) N0595.C.uL 0 = true := by decide +kernel
theorem b5 : checkSufB (cntNC (lE 595)) (tget N0595.C.et) N0595.C.tL 0 = true := by decide +kernel
theorem bv : validB 595 N0595.C.uL N0595.C.tL = true := by decide +kernel
theorem m99 : chkM 595 N0595.C 99 = true := by decide +kernel
theorem m60 : chkM 595 N0595.C 60 = true := by decide +kernel
theorem m30 : chkM 595 N0595.C 30 = true := by decide +kernel
theorem stmt2 : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 595 → f 595 < A.card →
    ∀ m, 1 ≤ m → m ≤ 595 / 6 → HasCycle A (2 * m + 1) :=
  statement_of_parts2 N0595.hv N0595.h1 N0595.h2 N0595.h3 N0595.h4 N0595.h5 (by
    intro m h1 h2
    have h3 : m ≤ 99 := by omega
    interval_cases m
    · exact N0595.m1
    · exact N0595.m2
    · exact N0595.m3
    · exact N0595.m4
    · exact N0595.m5
    · exact N0595.m6
    · exact N0595.m7
    · exact N0595.m8
    · exact N0595.m9
    · exact N0595.m10
    · exact N0595.m11
    · exact N0595.m12
    · exact N0595.m13
    · exact N0595.m14
    · exact N0595.m15
    · exact N0595.m16
    · exact N0595.m17
    · exact N0595.m18
    · exact N0595.m19
    · exact N0595.m20
    · exact N0595.m21
    · exact N0595.m22
    · exact N0595.m23
    · exact N0595.m24
    · exact N0595.m25
    · exact N0595.m26
    · exact N0595.m27
    · exact N0595.m28
    · exact N0595.m29
    · exact N0595.m30
    · exact N0595.m31
    · exact N0595.m32
    · exact N0595.m33
    · exact N0595.m34
    · exact N0595.m35
    · exact N0595.m36
    · exact N0595.m37
    · exact N0595.m38
    · exact N0595.m39
    · exact N0595.m40
    · exact N0595.m41
    · exact N0595.m42
    · exact N0595.m43
    · exact N0595.m44
    · exact N0595.m45
    · exact N0595.m46
    · exact N0595.m47
    · exact N0595.m48
    · exact N0595.m49
    · exact N0595.m50
    · exact N0595.m51
    · exact N0595.m52
    · exact N0595.m53
    · exact N0595.m54
    · exact N0595.m55
    · exact N0595.m56
    · exact N0595.m57
    · exact N0595.m58
    · exact N0595.m59
    · exact N0595.m60
    · exact N0595.m61
    · exact N0595.m62
    · exact N0595.m63
    · exact N0595.m64
    · exact N0595.m65
    · exact N0595.m66
    · exact N0595.m67
    · exact N0595.m68
    · exact N0595.m69
    · exact N0595.m70
    · exact N0595.m71
    · exact N0595.m72
    · exact N0595.m73
    · exact N0595.m74
    · exact N0595.m75
    · exact N0595.m76
    · exact N0595.m77
    · exact N0595.m78
    · exact N0595.m79
    · exact N0595.m80
    · exact N0595.m81
    · exact N0595.m82
    · exact N0595.m83
    · exact N0595.m84
    · exact N0595.m85
    · exact N0595.m86
    · exact N0595.m87
    · exact N0595.m88
    · exact N0595.m89
    · exact N0595.m90
    · exact N0595.m91
    · exact N0595.m92
    · exact N0595.m93
    · exact N0595.m94
    · exact N0595.m95
    · exact N0595.m96
    · exact N0595.m97
    · exact N0595.m98
    · exact N0595.m99
    )

