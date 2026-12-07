import Erdos883.CnCerts.N0595
open Erdos883 Erdos883.Cn Assembly

def chkG (n N : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (n + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' => if leaf D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkG n N leaf fuel D0 mid r0 r1 rest' with
        | some rest'' => chkG n N leaf fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkG n N leaf fuel D0 D1 r0 mid rest' with
        | some rest'' => chkG n N leaf fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

def leafS (n N : ℕ) (tb : Tabs) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
      decide (0 ≤ ((List.range m).map (modelF n tb D1' (r1' + t) t
        (bmTU NT r1' k0 j t (NT - 1 - r1' - tb.tt (k0 - 1))))).sum)
  else
      decide (0 ≤ ((List.range m).map (modelF n tb D1' (r1' + t) (uuE t)
        (bmUU NT r1' k0 j t (k0 - 2 - tb.nu (k0 - 1))))).sum)

def leafB (n N : ℕ) (tb : Tabs) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
      decide (0 ≤ ((List.range m).map (fun d => (bmTU NT r1' k0 j t (NT - 1 - r1' - tb.tt (k0 - 1)) d).2)).sum)
  else
      decide (0 ≤ ((List.range m).map (fun d => (bmUU NT r1' k0 j t (k0 - 2 - tb.nu (k0 - 1)) d).2)).sum)

def runG (leaf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (chkG 595 N0595.C.uL.length leaf (N0595.T99.length + 1) 0 N0595.C.uL.length 0 ((595 + 3) / 6) N0595.T99).isSome
