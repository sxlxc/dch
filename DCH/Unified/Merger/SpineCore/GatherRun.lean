module
public import DCH.Unified.Merger.SpineCore.Gather
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

def record (h : Heap) (xs : List ℕ) (n : ℕ) :=
  xs.map (snapshot h) ++ List.replicate (n-xs.length) blank

theorem gather_exec {s : State} {h f : Heap} {js : List Slot} {xs ys : List ℕ}
    (nd : js.Nodup) (cap : xs.length ≤ js.length) (chain : Walk h 8 (xs ++ ys))
    (uniq : (xs ++ ys).Nodup) (sp : Split s.heap h f)
    (cur : s.reg 5 = front (xs ++ ys)) (stop : s.reg 6 = front ys) :
    ∃ t, (gather js).exec s = some t ∧ Frame s t js ∧
      js.map (readSlot t) = record h xs js.length := by
  induction js generalizing s xs with
  | nil =>
    have e : xs = [] := by simpa using cap
    subst xs
    exact ⟨s,rfl,⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
  | cons j js ih =>
    obtain ⟨free,nd⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil =>
      have eq : s.reg 5 = s.reg 6 := cur.trans stop.symm
      obtain ⟨fr,saved,next⟩ := put_spec s j blank (s.reg 6)
      obtain ⟨t,run,frame,slots⟩ := ih (xs:=[]) (s:=put s j blank (s.reg 6))
        nd (Nat.zero_le _) chain uniq sp (next.trans stop) ((fr.low 6 (by decide) (by decide)).trans stop)
      refine ⟨t,?_,fr.cons frame,?_⟩
      · rw [gather,Step.exec,empty_step eq,Option.bind_some,run]
      rw [List.map_cons,frame.other _ free,saved,slots]
      simp [record,List.replicate_succ]
    | cons i xs =>
      obtain ⟨⟨row,lk,nxt⟩,tail⟩ := chain
      obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp uniq
      have ne : s.reg 5 ≠ s.reg 6 := by
        rw [cur,stop]
        cases ys with
        | nil => simp [front,optPtr]
        | cons y ys =>
          have diff : i ≠ y := fun e => fresh (List.mem_append_right _ (by simp [e]))
          simp [front,optPtr,diff]
      obtain ⟨fr,saved,next⟩ := put_spec s j (.ptr i,row 0,row 1) (row 8)
      obtain ⟨t,run,frame,slots⟩ := ih (s:=put s j (.ptr i,row 0,row 1) (row 8)) nd (Nat.le_of_succ_le_succ cap) tail uniq sp
        (next.trans nxt) ((fr.low 6 (by decide) (by decide)).trans stop)
      refine ⟨t,?_,fr.cons frame,?_⟩
      · rw [gather,Step.exec,full_step (i:=i) cur ne (sp.read lk),Option.bind_some,run]
      rw [List.map_cons,frame.other _ free,saved,slots]
      simp [record,snapshot,lk]

def slots := List.finRange 24
def cells := slots.map dst
def words (xs : List ℕ) := xs.map Word.ptr ++ List.replicate (24-xs.length) Word.nil
def outside (a : Lists) (xs : List ℕ) := prune a (words xs)

theorem recorded {s : State} {h : Heap} {xs : List ℕ}
    (eq : slots.map (readSlot s) = record h xs 24) : cells.map s.reg = words xs := by
  have e := congrArg (List.map Prod.fst) eq
  simpa [cells,readSlot,record,List.map_map,Function.comp_def,snapshot,blank,words] using e

theorem exterior (a : Lists) (xs : List ℕ) (d : Bool) (i : ℕ) :
    i ∈ outside a xs d ↔ i ∈ a d ∧ i ∉ xs := by
  simp [outside,prune,words,List.mem_replicate]


end Extract

end DCH.Unified.Merger.SpineCore
