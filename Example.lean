module
public import Debit
@[expose] public section

open Debit
namespace Sample
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
def pre : List Tick := [⟨749531,(-1,-1),(-2,-2),4⟩,
 ⟨749532,(0,-1),(-1,-1),3⟩,
 ⟨749533,(0,-2),(0,-2),3⟩,
 ⟨749534,(-1,-2),(-1,-3),4⟩,
 ⟨749535,(-1,-1),(-2,-2),0⟩,
 ⟨749536,(-2,-1),(-2,-2),4⟩,
 ⟨749537,(-2,0),(-3,-1),3⟩,
 ⟨749538,(-1,0),(-2,0),3⟩,
 ⟨749539,(-1,-1),(-1,-1),1⟩,
 ⟨749540,(0,-1),(-1,-1),4⟩,
 ⟨749541,(0,-2),(0,-2),4⟩,
 ⟨749542,(-1,-2),(-1,-3),0⟩,
 ⟨749543,(-1,-3),(-1,-3),4⟩,
 ⟨749544,(-2,-3),(-2,-4),4⟩]
def d : Batch := ⟨⟨749545,(-2,-2),(-3,-3),3⟩,(-2,-2),[⟨749546,(-1,-2),(-2,-2),1⟩,
 ⟨749547,(-1,-1),(-2,-2),2⟩,
 ⟨749548,(-2,-1),(-2,-2),0⟩],⟨749549,(-2,-2),(-2,-2),4⟩⟩
def post : List Tick := [⟨749550,(-3,-2),(-3,-3),4⟩,
 ⟨749551,(-3,-1),(-4,-2),4⟩,
 ⟨749552,(-2,-1),(-3,-1),1⟩,
 ⟨749553,(-2,0),(-3,-1),4⟩,
 ⟨749554,(-1,0),(-2,0),4⟩,
 ⟨749555,(-1,-1),(-1,-1),3⟩]
def g : Gap := ⟨⟨749531,(-1,-1),(-2,-2),4⟩,⟨749555,(-1,-1),(-1,-1),3⟩⟩
def raw := pre ++ [d.opening] ++ d.scans ++ [d.closing] ++ post
def short := pre ++ [d.fake] ++ post
def ends (p : Site) : Face × Face :=
 let (x,y) := p
 if (x+y)%2=0 then ((x,y),(x-1,y-1)) else ((x-1,y),(x,y-1))
def S (p : Face) := decide (p ≠ (0,0))
theorem clocks : ∀ e, ∃ k, Reads e k raw := by
  intro e
  by_cases h8_0 : e = (-1, -1)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h7_1 : e = (0, -1)
  · subst e; exact ⟨3, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h7_2 : e = (0, -2)
  · subst e; exact ⟨3, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_3 : e = (-1, -2)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_4 : e = (-2, -1)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h7_5 : e = (-2, 0)
  · subst e; exact ⟨3, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h7_6 : e = (-1, 0)
  · subst e; exact ⟨3, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_7 : e = (-1, -3)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_8 : e = (-2, -3)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_9 : e = (-2, -2)
  · subst e; exact ⟨3, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_10 : e = (-3, -2)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  by_cases h8_11 : e = (-3, -1)
  · subst e; exact ⟨4, by simp [raw,pre,post,d,Reads] <;> decide +kernel⟩
  refine ⟨0, ?_⟩
  simp [raw,pre,post,d,Reads,eq_comm, *]
theorem nonzero : charge short g = 1 ∧ localN S [d] = 1 := by decide +kernel
theorem instanceBound : ([g].map (charge short)).sum ≤ 3 * localN S [d] := by
  have red : Red raw short [d] := by
    apply Red.step (d:=d) (pre:=pre) (post:=post)
    · simp [Batch.Legal,d,right,orig]
    · exact Red.done _
  apply Debit.localized red _ _ _ clocks ends S
  · simp [raw,pre,d,post,List.mem_cons]
    all_goals repeat' first | apply And.intro | decide +kernel
  · simp [g,S,ends]
  · unfold Chron raw pre post d
    simp
  · simp
  · simp [Gap.valid,g,short,pre,d,post,Batch.fake,inside,right,orig]
#print axioms instanceBound
end Sample
