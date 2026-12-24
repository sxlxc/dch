module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Route
public import DCH.Unified.Merger.DisjointCoreBack.Sites
public import DCH.Unified.Merger.DisjointCoreWindow.ArchivePath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreBack MergerBands
open DisjointCoreWindow.ArchivePath (Walk)
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

abbrev SegmentPorts := Fin 8 → Word

/-- The plain and crossing chains each supply a head and tail. -/
def segmentPorts (z : Segment) (plain crossing : List ℕ) : SegmentPorts :=
  ![front plain, optPtr plain.getLast?, front crossing, optPtr crossing.getLast?,
    optPtr z.pre, optPtr z.post, .ptr z.root, .nil]

def linkArchive : Step 8 10 :=
  .ifEq 1 7 .skip (.ifEq 2 7 .skip (.seq (.write 1 1 2) (.write 2 0 1)))

def linkHeap (h : Heap) (plain crossing : List ℕ) : Heap :=
  if plain.isEmpty || crossing.isEmpty then h
  else updField (updField h plain.getLast? 1 (front crossing)) crossing.head? 0 (optPtr plain.getLast?)

@[simp] theorem linkHeap_keys (h : Heap) (plain crossing : List ℕ) :
    (linkHeap h plain crossing).keys = h.keys := by unfold linkHeap; split <;> simp

private theorem link_exec (z : Segment) {h : Heap} {l r : List ℕ}
    (left : Walk h 1 l) (right : Walk h 1 r) :
    linkArchive.exec ⟨segmentPorts z l r,h⟩ =
      some ⟨segmentPorts z l r,linkHeap h l r⟩ := by
  cases l with
  | nil => rfl
  | cons i is =>
    cases r with
    | nil => rfl
    | cons j js =>
      let k := (i::is).getLast (by simp)
      have last : (i::is).getLast? = some k := List.getLast?_eq_some_getLast _
      obtain ⟨a,ra⟩ := Finmap.mem_iff.mp (left.member (List.mem_of_getLast? last))
      obtain ⟨_,rb⟩ := Finmap.mem_iff.mp (right.member List.mem_cons_self)
      have mem : j ∈ (updField h (some k) 1 (.ptr j)).keys := by
        rw [updField_keys,Finmap.mem_keys]
        exact Finmap.mem_of_lookup_eq_some rb
      obtain ⟨b,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
      rw [updField,ra] at rd
      simp only [linkArchive,Step.exec]
      simp [segmentPorts,last,optPtr,front,ra,rd,linkHeap,updField]

theorem linkArchive_runs (z : Segment) {h : Heap} {l r : List ℕ}
    (left : Walk h 1 l) (right : Walk h 1 r) :
    (linkArchive.toRoutine 7).Runs ⟨segmentPorts z l r,h⟩
      ⟨segmentPorts z l r,linkHeap h l r⟩ 5 h.keys.card :=
  (Step.sound _ _ (link_exec z left right)).1

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
