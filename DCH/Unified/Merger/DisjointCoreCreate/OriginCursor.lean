module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerBands.Gaps SymbolicCreate
namespace Origins
variable {B : MergerInit.Retain.Book} {x : Data}

inductive Cursor (B : MergerInit.Retain.Book) (h : Heap) : Word → Word → Word → Word → List SymGap → Prop
  | done (a b c) : Cursor B h a b .nil c []
  | active {w l r m lo hi bs xs} (bands : MergerInit.Retain.Records B h w bs)
      (left : MergerInit.Retain.Col B h l lo) (right : MergerInit.Retain.Col B h r hi) (entries : MergerInit.Retain.Entries B h .nil xs m) :
      Cursor B h w l r m (bs.flatMap cells ++ divide lo hi xs)

def At (B : MergerInit.Retain.Book) (f : Heap) (s : Mem) (gs : List SymGap) := s.reg 8 = .nil ∧
  Cursor B f (s.reg 0) (s.reg 1) (s.reg 2) (s.reg 3) gs

variable {h k : Heap} {w l r m : Word} {gs : List SymGap} {s : Mem} {bs : List Band}

theorem Cursor.mono (p : Cursor B h w l r m gs) (sub : HeapSub h k) : Cursor B k w l r m gs := by
  cases p with
  | done => exact .done ..
  | active b lo hi x =>
    exact .active (b.mono sub) (lo.mono sub)
      (hi.mono sub) (x.mono sub)

theorem Cursor.end_ (p : Cursor B h w l r m gs) : r = .nil ↔ gs = [] := by
  cases p with
  | done => simp
  | active band left right entries =>
    rename_i xs;clear entries
    obtain ⟨_,e,_⟩ := right.1
    cases xs <;> simp [e,divide]

def start : Micro := .ifEq 0 8 (.clear 2)
  (.seqList [.read 0 0 1,.read 0 1 2,.read 0 3 3,.read 0 2 0])

theorem start_runs (inc : HeapSub h s.heap) (a : MergerInit.Retain.Records B h (s.reg 0) bs) (nil : s.reg 8 = .nil) :
    ∃ t, (start.toRoutine 8).Runs s t 8 s.size ∧ t.heap = s.heap ∧
      At B h t (bs.flatMap cells) ∧ t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 := by
  generalize e : s.reg 0 = cur at a
  cases a with
  | nil =>
    have ev : start.exec s = some (s.put 2 .nil) := by simp [start,Step.exec,e,nil]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,⟨nil,.done ..⟩,rfl,rfl⟩
  | @snoc i r lo hi xs bs lk x y items prev =>
    let t := (((s.put 1 (r 0)).put 2 (r 1)).put 3 (r 3)).put 0 (r 2)
    have ev : start.exec s = some t := by
      simp +decide [start,Step.seqList,Step.exec,e,nil,Store.put,t,inc _ _ lk]
    rw [List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,(Step.sound _ _ ev).1,rfl,⟨nil,.active prev x y items⟩,rfl,rfl⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
