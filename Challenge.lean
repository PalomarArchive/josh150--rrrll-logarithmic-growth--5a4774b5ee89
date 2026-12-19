module
public import Std
@[expose] public section


/- Physical coordinates increase east and south. The unbounded visit count v is read modulo five before incrementing. The record includes the terminal site. -/

namespace Ant
/-- Integer lattice coordinates, east and south positive. -/
abbrev P := Int × Int
/-- Cardinal headings north, east, south and west. -/
inductive Dir | N | E | S | W deriving DecidableEq
open Dir
/-- Clockwise quarter turn. -/
def right : Dir → Dir | N => E | E => S | S => W | W => N
/-- Counterclockwise quarter turn. -/
def left : Dir → Dir | N => W | W => S | S => E | E => N
/-- Neighbor one lattice step from p in the given direction. -/
def go (p : P) : Dir → P
 | N => (p.1,p.2-1)
 | E => (p.1+1,p.2)
 | S => (p.1,p.2+1)
 | W => (p.1-1,p.2)
/-- Northwest corner of the unit face to the right of the incoming heading at p. -/
def nw (p : P) : Dir → P
 | N => p
 | E => (p.1-1,p.2)
 | S => (p.1-1,p.2-1)
 | W => (p.1,p.2-1)
/-- Pre-turn site p, incoming direction d and departure counts v at all sites. -/
structure World where
 p : P
 d : Dir
 v : P → Nat
/-- Number of previous departures here modulo five. -/
def phase (w : World) := w.v w.p % 5
/-- Turn right at phases zero through two and left at phases three and four. -/
def out (w : World) := if phase w < 3 then right w.d else left w.d
/-- Use the old phase to turn, increment only the departure count here and move one unit. -/
def step (w : World) : World :=
 ⟨go w.p (out w), out w, fun q => w.v q + if q = w.p then 1 else 0⟩
/-- World after t moves from the origin facing north with every count zero. -/
def run : Nat → World
 | 0 => ⟨(0,0),N,fun _ => 0⟩
 | t+1 => step (run t)
/-- Right-hand face before turn t, identified by its northwest corner. -/
def face (t : Nat) := nw (run t).p (run t).d
/-- Infinity norm of a site relative to the origin. -/
def norm (p : P) := max p.1.natAbs p.2.natAbs
/-- Largest site norm over times zero through T inclusive. -/
def record : Nat → Nat
 | 0 => 0
 | t+1 => max (record t) (norm (run (t+1)).p)
/-- Number of times t less than T with the initial right-hand face, including time zero when T is positive. -/
def home : Nat → Nat
 | 0 => 0
 | t+1 => home t + if face t = (0,0) then 1 else 0

end Ant
namespace Blank
open Ant
/-- For every positive horizon, bound ordinary home time and both sides of the displacement record by integer inequalities. Subtraction truncates at zero. -/
theorem logarithmicGrowth (T : Nat) (h : 1 ≤ T) :
 T ≤ 50*(home T+3) ∧
 50^(record T-2) ≤ 49^(record T-2)*T ∧
 T ≤ 20^(5*record T+1) :=
 by sorry
/-- The record has logarithmic order. Nat.log2 is the floor of the base-two logarithm. -/
theorem binaryOrder (T : Nat) (h : 1 ≤ T) :
 T.log2 ≤ 25*record T + 5 ∧ record T ≤ 35*T.log2 + 36 := by sorry
end Blank
