module
public import DCH.Unified.Merger.ColumnRay.Padding
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

structure Slots where
  a : Option Loc
  b : Option Loc
  c : Option Loc
  d : Option Loc

def Slots.left (g : Slots) := g.a.toList ++ g.b.toList
def Slots.right (g : Slots) := g.c.toList ++ g.d.toList
def addr (v : Option Loc) := DCH.Unified.JoinDelete.optPtr (v.map Loc.addr)
def Slots.read (g : Slots) (a b c d : Word) :=
  a = addr g.a ∧ b = addr g.b ∧ c = addr g.c ∧ d = addr g.d

structure Peel where
  g : Slots
  start : Word
  stop : Word

def Peel.fits (z : Peel) (s : Splitter.Mem) :=
  z.g.read (s.reg 16) (s.reg 17) (s.reg 18) (s.reg 19) ∧
  s.reg 20 = z.start ∧ s.reg 21 = z.stop

def Peel.add (z : Peel) (v : Loc) (n : Word) : Peel :=
  if West v then ⟨{z.g with a := z.g.b,b := some v},n,n⟩
  else if Inner v then {z with stop := n}
  else {z with g := {z.g with c := z.g.d,d := some v}}

def walk (post : List Loc) : List Loc → Peel → Peel
  | [], z => z
  | v::vs, z => walk post vs (z.add v (Direct.first (vs++post)))

def shiftW : Splitter.Micro := .seqList [.copy 17 16,.copy 31 17,.copy 3 20,.copy 3 21]
def shiftE : Splitter.Micro := .seqList [.copy 19 18,.copy 31 19]
def checkWest : List ℝ → Splitter.Micro
  | [] => shiftE
  | x::xs => .seq (.const x 2) (.ifEq 1 2 shiftW (checkWest xs))

def peelOne : Splitter.Micro := .seqList [
  .read 31 2 1,.read 1 5 1,.read 31 1 3,.const 0 2,
  .ifEq 1 2 (.copy 3 21) (checkWest [1,3,5,7]),.copy 3 31]
def peelLoop : Splitter.Code := repeatWhileNeq 31 30 27 (peelOne.toRoutine 27)

variable {s : Splitter.Mem} {v : Loc} {z : Peel} {x : Data} {b : Bool}
  {pre vs post : List Loc}

theorem peel_read {row : Record} (rd : s.heap.lookup v.addr = some row)
    (n : row 1 = Direct.first vs) (c : row 2 = .ptr v.cache) (ca : Shadow.Cache s.heap v)
    (ptr : s.reg 31 = .ptr v.addr) (fit : z.fits s)
    (cls : West v ∨ Inner v ∨ East v) :
    ∃ t, (peelOne.toRoutine 27).Runs s t 40 s.size ∧ t.heap = s.heap ∧
      (z.add v (Direct.first vs)).fits t ∧ t.reg 31 = Direct.first vs ∧ t.reg 30 = s.reg 30 := by
  have pad5 := (field_five v).2
  suffices ∃ t, peelOne.exec s = some t ∧ t.heap = s.heap ∧
      (z.add v (Direct.first vs)).fits t ∧ t.reg 31 = Direct.first vs ∧ t.reg 30 = s.reg 30 by
    obtain ⟨t,ex,h⟩ := this
    exact ⟨_,(Step.sound _ _ ex).1.mono (by decide) le_rfl,h⟩
  obtain ⟨⟨a,b',d,e⟩,f,g⟩ := fit
  simp only [West,Inner,East,Set.mem_insert_iff,Set.mem_singleton_iff] at cls
  unfold Shadow.Cache at ca
  simp +decide [peelOne,Step.seqList,Step.exec,ptr,rd,n,c,ca,pad5,Store.put,checkWest,shiftW,shiftE]
  rcases cls with (h|h|h|h)|h|(h|h|h|h) <;>
    norm_num [h,Peel.fits,Slots.read,Peel.add,West,Inner,Store.put,a,b',d,e,f,g] <;> rfl

theorem peel_one (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ v::vs)
    (ptr : s.reg 31 = .ptr v.addr) (fit : z.fits s)
    (cls : West v ∨ Inner v ∨ East v) :
    ∃ t, (peelOne.toRoutine 27).Runs s t 40 s.size ∧ t.heap = s.heap ∧
      (z.add v (Direct.first vs)).fits t ∧ t.reg 31 = Direct.first vs ∧ t.reg 30 = s.reg 30 := by
  obtain ⟨row,rd,n,c,_⟩ := live.row eq
  exact peel_read rd n c (live.cache v (by simp [eq])) ptr fit cls

end DCH.Unified.Merger.ColumnRay
