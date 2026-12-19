module
public import Order
@[expose] public section
namespace Blank
open Ant
/-- For every positive horizon, bound ordinary home time and both sides of the displacement record by integer inequalities. Subtraction truncates at zero. -/
theorem logarithmicGrowth (T : Nat) (h : 1 ≤ T) :
 T ≤ 50*(home T+3) ∧
 50^(record T-2) ≤ 49^(record T-2)*T ∧
 T ≤ 20^(5*record T+1) :=
 by exact Ant.logarithmicGrowth T h
/-- The record has logarithmic order. Nat.log2 is the floor of the base-two logarithm. -/
theorem binaryOrder (T : Nat) (h : 1 ≤ T) :
 T.log2 ≤ 25*record T + 5 ∧ record T ≤ 35*T.log2 + 36 := by exact Ant.binaryOrder T h
end Blank
#print axioms Blank.logarithmicGrowth
#print axioms Blank.binaryOrder
