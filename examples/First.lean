import LeanLB

-- A first end-to-end check: Nat recursion, List, higher-order functions, Bool.

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def fibMain : Nat := fib 20

def sumMain : Nat := (List.range 1000).foldl (· + ·) 0

def lenMap : Nat := ((List.range 500).map (· * 3)).filter (· % 2 == 0) |>.length

def check : Bool := (List.range 25).all fun n => fib n ≤ 2 ^ n

#eval (fibMain, sumMain, lenMap, check)
#lbs_export fibMain "out/Fib.lbs"
#lbs_export sumMain "out/Sum.lbs"
#lbs_export lenMap "out/LenMap.lbs"
#lbs_export check "out/Check.lbs"
