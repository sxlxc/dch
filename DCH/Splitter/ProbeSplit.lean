module

public import DCH.Splitter.ProbeFinger
import Mathlib.Tactic

/-! Return the two inclusive balanced chains and the observed pivot together. The charge combines the protected-search rounds and the actual visits of fingerSplit. Suspension keeps the same tree with the stage pointer returned by the walk. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


open FingerTree
variable {β : Type}

abbrev Cell (α β : Type) := Item α (β × Option (Finger α))

inductive Response (α β : Type) where
  | found (x : α) (label : β) (left right : Cursor α)
  | pause (resume : Node (Cell α β))
  | invalid

/-- All choices here depend on the linked record reached by the walk.
The pivot already has a finger, so there is no rank-to-leaf search. -/
def split (test : α → Bool × Bool) (ptr : Node (Cell α β)) : Response α β × ℕ :=
  match walk (Item.inspect test) ptr with
  | (.found (.real x (id,some f)),time) =>
    let r := (fingerSplit f.path f.links x).val
    (.found x id r.1 r.2.1,time+r.2.2)
  | (.pause ptr',time) => (.pause ptr',time)
  | (_,time) => (.invalid,time)

def loaded (s : Slice α) (label : ℕ → β) (ptrs : ℕ → Option (Finger α))
    {old : ProtectedColoring s.size} (state : State old) : Node (Cell α β) :=
  resident s (fun i => (label i,ptrs i)) state

variable {s : Slice α} {old c : ProtectedColoring s.size} {state : State old}
  {shrink : old.Shrinks c} {test : α → Bool × Bool} {rep : s.Realizes test c}
  {ptrs : ℕ → Option (Finger α)} {budget : ℕ}

theorem paused (label : ℕ → β) (ptrs : ℕ → Option (Finger α)) {next : State c}
    {covers : ∀i,¬c.Uncolored i}
    (hit : (s.query state shrink test rep).1=.pause next covers) :
    let clock := (s.query state shrink test rep).2
    split test (loaded s label ptrs state)=(.pause (loaded s label ptrs next),clock) ∧
      state.moves+clock=next.moves+1 := by
  have visit := search s (fun i => (label i,ptrs i)) state shrink test rep
  have fee := s.query_charge state shrink test rep
  dsimp only at visit fee ⊢
  rw [hit] at fee visit
  exact ⟨by rw [split,loaded,visit]; rfl,fee⟩

theorem cut (label : ℕ → β) (backed : Backed s ptrs budget)
    {i : ℕ} (hi : i < s.size) {free : c.Uncolored (i+1)}
    (hit : (s.query state shrink test rep).1=.cut (i+1) free) :
    ∃l r time,split test (loaded s label ptrs state)=(.found (s.get i hi) (label (i+1)) l r,time) ∧
      l.items=(s.left (i+1) hi).items ∧ r.items=(s.right (i+1) hi).items ∧
      state.moves+time+l.splitCredit+r.splitCredit+
        (s.left (i+1) hi).credit+(s.right (i+1) hi).credit ≤
        budget+sizeCredit s.size+s.credit+75 := by
  obtain ⟨f,there,rank,seq,credit⟩ := backed i hi
  have visit := search s (fun i => (label i,ptrs i)) state shrink test rep
  have fee := s.query_charge state shrink test rep
  dsimp only at visit fee
  rw [hit] at fee visit
  have pivot : tagged s (fun k => (label k,ptrs k)) (i+1)=
      .real (s.get i hi) (label (i+1),some f) := by
    simp [tagged,there,hi]
  rw [answer,pivot] at visit
  let x := s.get i hi
  let result := fingerSplit f.path f.links x
  let left := result.val.1
  let right := result.val.2.1
  refine ⟨left,right,(s.query state shrink test rep).2+result.val.2.2,?_,?_,?_,?_⟩
  · rw [split,loaded,visit]
  · obtain ⟨leftEq,_,_⟩ := result.property
    rw [Slice.left_items,←seq,f.path.fill_eq,List.append_assoc,List.singleton_append]
    conv_rhs => arg 1; rw [←rank]
    exact leftEq.trans (by rw [List.take_succ_eq_append_getElem (by simp)];simp [x])
  · obtain ⟨_,rightEq,_⟩ := result.property
    rw [Slice.right_items,←seq,f.path.fill_eq,List.append_assoc,List.singleton_append,Nat.add_sub_cancel]
    conv_rhs => arg 1; rw [←rank]
    exact rightEq.trans (by simp [x])
  · have paid := split_amortized f.path f.links x
    change result.val.2.2+left.splitCredit+right.splitCredit≤
      f.path.credit+0+sizeCredit (f.path.fill [x]).length+65 at paid
    change state.moves+_+(s.left (i+1) hi).credit+(s.right (i+1) hi).credit≤s.credit+10 at fee
    change f.path.fill [x]=s.items at seq
    rw [seq,Slice.length_items] at paid
    omega

end DCH.OracleArray.ProbeTree
