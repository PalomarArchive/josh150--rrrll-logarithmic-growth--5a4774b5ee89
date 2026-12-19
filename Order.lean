module
public import Main
@[expose] public section


namespace Ant
-- Each block of 35 layers costs at least a factor of two in time.
theorem blocks (n k : Nat) (h : 35*k ≤ n) : 49^n * 2^k ≤ 50^n := by
 obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
 rw [Nat.pow_add,Nat.pow_add 50,Nat.mul_right_comm,Nat.pow_mul,Nat.pow_mul 50,
   ← Nat.mul_pow]
 exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem binaryOrder (T : Nat) (h : 1 ≤ T) :
 T.log2 ≤ 25*record T + 5 ∧ record T ≤ 35*T.log2 + 36 := by
 constructor
 · have a := Nat.le_trans (exponentialLower T)
     (Nat.pow_le_pow_left (show 20 ≤ 2^5 by decide) _)
   rw [← Nat.pow_mul] at a
   have b := Nat.le_trans (Nat.log2_self_le (by omega : T ≠ 0)) a
   have j := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2)))).mpr b
   rw [Nat.log2_two_pow] at j
   omega
 · apply Classical.byContradiction
   intro bad
   have a := blocks (record T-2) (T.log2+1) (by omega)
   have b := Nat.le_of_mul_le_mul_left (Nat.le_trans a (upper T h)) (Nat.pow_pos (by decide))
   exact Nat.not_le_of_lt Nat.lt_log2_self b
#print axioms binaryOrder
end Ant
