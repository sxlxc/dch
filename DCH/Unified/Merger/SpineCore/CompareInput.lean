module
public import DCH.Unified.Merger.SpineCore.Linked
public import DCH.Unified.Merger.DisjointCoreFront.ShadowGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open Physical.BridgeCode (Script ops Atom)
open Shadow
open SymbolicCreate (TaggedPointRow)

structure Args where
  a : Loc
  b : Loc
  q : Loc
  r : Option Loc

def Args.test (w : Args) (dir : Bool) (v : Loc) :=
  column dir v.point w.a.point w.b.point w.q.point (w.r.map Loc.point)

def CachedAt (h : Heap) (v : Loc) := TaggedPointRow h v.cache v.point
def Ready (s : Mem) (w : Args) := Has s 2 w.a.point ∧ Has s 3 w.b.point ∧
  Has s 4 w.q.point ∧ Holds s 5 (w.r.map Loc.point)

def Bound (h : Heap) (b : BoundRec) := ∃ r, h.lookup b.addr = some r ∧
  r 0 = .scalar b.kind.code ∧ r 1 = .ptr b.vertex.cache ∧
  r 2 = optPtr (b.line.map Line.addr) ∧ r 4 = .ptr b.vertex.addr

def Ray (h : Heap) (l : Line) := ∃ r, h.lookup l.addr = some r ∧
  r 0 = .ptr l.a.cache ∧ r 1 = .ptr l.b.cache ∧
  r 2 = optPtr (l.hitA.map Loc.cache) ∧ r 3 = optPtr (l.hitB.map Loc.cache)

def Adj (h : Heap) (high : Bool) (a b : Loc) :=
  (∃ r, h.lookup (if high then a else b).addr = some r ∧
    r (if high then 1 else 3) = .ptr (if high then b else a).addr) ∧
  ∃ r, h.lookup (if high then b else a).addr = some r ∧
    r 2 = .ptr (if high then b else a).cache

inductive Input (h : Heap) (b : BoundRec) (high : Bool) : Bool → Args → Prop where
  | origin (k : b.kind = .established) (c : CachedAt h b.vertex) :
      Input h b high false ⟨b.vertex,b.vertex,b.vertex,none⟩
  | exit (k : b.kind = .established) (l : Line) (m : b.line = some l)
      (rd : Ray h l) (q : Loc) (e : l.hitA = some q) (a : CachedAt h l.a)
      (u : CachedAt h l.b) (v : CachedAt h q) (r : Cached h l.hitB) :
      Input h b high true ⟨l.a,l.b,q,l.hitB⟩
  | meet {useExit : Bool} (k : b.kind = .equality) (l : Line) (m : b.line = some l)
      (rd : Ray h l) (p q : Loc) (e : b.vertex = if high then p else q)
      (pair : Adj h high p q) (a : CachedAt h p) (u : CachedAt h q)
      (v : CachedAt h l.a) (r : CachedAt h l.b) :
      Input h b high useExit ⟨p,q,l.a,some l.b⟩

def crossing (high : Bool) : Shadow.Code :=
  ops [.read 13 2 12,.read 12 0 4,.read 12 1 5,.read 13 4 6,
    .read 6 (if high then 1 else 3) 6,.read 13 1 (if high then 2 else 3),
    .read 6 2 (if high then 3 else 2)]
def established (useExit : Bool) : Shadow.Code :=
  if useExit then .seq (Physical.BridgeCode.load 13 2 13) descriptor
  else ops [.read 13 1 4,.read 13 1 2,.read 13 1 3,.assignment (.clear 5)]
def prepareArgs (high useExit : Bool) : Shadow.Code :=
  .seq (ops [.read 13 0 6,.assignment (.constant 0 7)])
    (.branch (.equal 6 7) (crossing high) (established useExit))

theorem has {s : Mem} {i : Slot} {v : Loc} (reg : s.reg (arg i) = .ptr v.cache)
    (c : CachedAt s.heap v) : Has s i v.point := by
  obtain ⟨_,lk,x,y,t⟩ := c
  exact ⟨_,_,reg,lk,x,y,t⟩

end Compare

end DCH.Unified.Merger.SpineCore.Init
