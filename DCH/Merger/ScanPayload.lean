module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CursorSupport
public import DCH.Merger.LocatedRefinement
import Mathlib.Tactic

/-! The array item at a vertex also carries a constant-size payload for
its outgoing edge. A comparison on a pair of cursors can return both
payloads without any search by coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {L M : List Point} {α β : Type}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

structure EdgeTape (L : List Point) (α : Type) where
  data : Array α
  size : data.size=L.length

namespace EdgeTape

def atEdge (t : EdgeTape L α) (i : ℕ) (h : i<L.length) : α :=
  t.data[i]'(t.size.symm ▸ h)

def get (t : EdgeTape L α) (c : EdgeCursor L) (h : 0<c.size) : α :=
  t.atEdge (c.position 0) (c.position_lt h)

def At (t : EdgeTape L α) (q : Point) (x : α) : Prop :=
  ∃ (i : ℕ) (hi : i<L.length), (edgeAt L i hi).On q ∧ t.atEdge i hi=x

theorem At.mem {t : EdgeTape L α} {q : Point} {x : α} (a : t.At q x) :
    ∃e∈edges L, e.On q ∧ ∃i hi,edgeAt L i hi=e ∧ t.atEdge i hi=x := by
  obtain ⟨i,hi,on,key⟩ := a
  exact ⟨_,by rw [←edges_get L i hi];exact List.getElem_mem _,on,i,hi,rfl,key⟩

variable (a : EdgeTape L α) (b : EdgeTape M β)

def collect (s : ArrayScan L M) : Option (α × β) :=
  if ha : 0<s.left.size then
    if hb : 0<s.right.size then some (a.get s.left ha,b.get s.right hb)
    else none
  else none

def Identifies (q : Point) (out : Option (α × β)) : Prop :=
  ∃ x y, out=some (x,y) ∧ a.At q x ∧ b.At q y

theorem collect_hit {back : Bool} {lo hi : ℝ} {q : Point} {l : EdgeCursor L} {r : EdgeCursor M}
    (sl : L.Pairwise (fun x y => x.1<y.1)) (sr : M.Pairwise (fun x y => x.1<y.1))
    (hit : (scanArrays back lo hi l r).hit=some q) :
    Identifies a b q (collect a b (scanArrays back lo hi l r)) := by
  obtain ⟨ha,hb,xa,xb⟩ := scanArrays_support l r sl sr hit
  rw [EdgeCursor.head_eq] at xa xb
  simp only [collect,ha,hb]
  exact ⟨_,_,rfl,⟨_,_,xa,rfl⟩,_,_,xb,rfl⟩

end EdgeTape

structure ScanReply (α β : Type) where
  answer : EventAnswer
  left : Option (α × β)
  right : Option (α × β)

variable (a : EdgeTape (UpperChain S) α) (b : EdgeTape (UpperChain U) β)

/-- The same pair visits and ray tests as in `inspectViews`. The extra
twelve units pay for the two exits, four cursor tests, four item reads,
and building the two constant-size answers. -/
def inspectWithEdges (e : Event) (i : EventViews A) (o : EventViews D) : TimeM ℕ (ScanReply α β) :=
  match e with
  | .selected _ _ v _ => do
    let l := shootArray (v.probe false) (o.left.cursor true)
    let r := shootArray (v.probe true) (o.right.cursor false)
    TimeM.tick (l.tests+r.tests+12)
    pure ⟨⟨l.point,r.point,l.tests+r.tests⟩,none,none⟩
  | .inverted _ _ _ _ _ => do
    let l := scanArrays true o.lo o.x (i.left.cursor true) (o.left.cursor true)
    let r := scanArrays false o.x o.hi (i.right.cursor false) (o.right.cursor false)
    TimeM.tick (l.visits+r.visits+12)
    pure ⟨⟨l.hit,r.hit,l.visits+r.visits⟩,a.collect b l,a.collect b r⟩

def ScanReply.Correct (x : ScanReply α β) (e : Event) : Prop :=
  x.answer=⟨e.answers.1,e.answers.2,e.work W⟩ ∧
    match e with
    | .selected .. => x.left=none ∧ x.right=none
    | .inverted _ _ _ l r => a.Identifies b l.point x.left ∧ a.Identifies b r.point x.right

theorem inspectWithEdges_exact (e : Event) (i : EventViews A) (o : EventViews D)
    (inner : i.Fits e) (outer : o.Fits e) (valid : e.Realized W) :
    let run := inspectWithEdges a b e i o
    ScanReply.Correct a b run.ret e ∧ run.time=e.work W+12 := by
  have result := inspectViews_correct e i o inner outer valid
  have cost := congrArg EventAnswer.comparisons result
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases e <;> exact result
  · cases e with
    | selected => exact ⟨rfl,rfl⟩
    | inverted =>
      exact ⟨a.collect_hit b (upperChain_increasing S) (upperChain_increasing U) (congrArg EventAnswer.left result),
        a.collect_hit b (upperChain_increasing S) (upperChain_increasing U) (congrArg EventAnswer.right result)⟩
  · cases e <;> simp only [inspectWithEdges,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,add_zero] <;>
      exact congrArg (·+12) cost

end DCH.Merger
