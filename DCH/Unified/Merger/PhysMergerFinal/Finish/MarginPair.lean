module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginExtract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

/-- One adjacent pair on each moving side. -/
def Wing (active : Bool) (vs : List ℕ) :=
  if active then ∃ a b, vs = [a,b] else vs = []

def west : Bool → Step 124 10
  | true => .read 5 7 5
  | false => .copy 6 5

def east : Bool → Step 124 10
  | true => .seq (.read 6 8 6) (.read 6 8 6)
  | false => .skip

variable {w e : Bool} {u v : List ℕ}

theorem west_exec (sp : Split s.heap h f) (path : line h (l ++ ((u ++ v) ++ r)))
    (pair : Wing w u) (before : s.reg 5 = optPtr (l ++ u).getLast?)
    (after : s.reg 6 = front (v ++ r)) :
    (west w).exec s = some (s.put 5 (front ((u ++ v) ++ r))) := by
  cases w
  · obtain rfl : u = [] := pair
    simp [west,Step.exec,after]
  obtain ⟨a,b,rfl⟩ : ∃ a b, u = [a,b] := pair
  have rev := path.2
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,
    List.nil_append,List.cons_append] at rev
  obtain ⟨row,lk,ptr⟩ := Walk.head (i:=b) (l:=r.reverse ++ v.reverse)
    (r:=a::l.reverse) (by simpa using rev : Walk h 7 _)
  simp [front] at ptr
  have fst : s.reg 5 = .ptr b := by simpa [optPtr] using before
  simp [west,Step.exec,fst,sp.read lk,ptr,front]

theorem east_exec (sp : Split s.heap h f) (path : line h (l ++ ((u ++ v) ++ r)))
    (pair : Wing e v) (after : s.reg 6 = front (v ++ r)) :
    (east e).exec s = some (s.put 6 (front r)) := by
  cases e
  · obtain rfl : v = [] := pair
    change s.reg 6 = front r at after
    simp [east,Step.exec,←after,Store.put]
  obtain ⟨a,b,rfl⟩ : ∃ a b, v = [a,b] := pair
  obtain ⟨row,lk,ptr⟩ := Walk.head (i:=a) (l:=l ++ u)
    (r:=b::r) (by simpa using path.1 : Walk h 8 _)
  obtain ⟨row',lk',ptr'⟩ := Walk.head (i:=b) (l:=l ++ u ++ [a])
    (r:=r) (by simpa using path.1 : Walk h 8 _)
  have fst : s.reg 6 = .ptr a := after
  have snd : row 8 = .ptr b := ptr
  simp +decide [east,Step.exec,fst,sp.read lk,snd,sp.read lk',ptr',Store.put]

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
