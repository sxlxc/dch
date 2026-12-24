module

public import DCH.Unified.Merger.GuardWindowBridge.Space
public import DCH.Unified.Merger.GuardWindowBridge.Balance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Tail
open Dispatch Wire
variable {d : Directory} {I J : Inputs} {a : Damage} {old : LocatorTable}
    {q : List Queue.Ticket} {rs : List SearchResult} {w : Store ServedWidth 10}

structure Output (j : Job I J a) where
  x : Config
  y : Config
  r : Fin 16 → Word

def left (w : Store ServedWidth 10) := w.reg (Fin.castAdd Queue.R Dispatch.first)
def right (w : Store ServedWidth 10) := w.reg (Fin.castAdd Queue.R Dispatch.second)

variable {j : Job I J a}

def Output.first (o : Output j) := plan j.left o.x
def Output.second (o : Output j) := plan j.right o.y

/-- Disjoint ownership at the two destructive transfers. The cut rows
and source rows returned by the first renewal may frame the second. -/
structure Layout (d : Directory) (old : LocatorTable) (p : Point) (ids : List ℕ)
    (o : Output j) (q : List Queue.Ticket) (rs : List SearchResult) (w : Store ServedWidth 10) : Prop where
  parts : ∀ f k g h : Rows 10, k.Disjoint f → g.Disjoint (k ∪ f) → h.Disjoint (g ∪ (k ∪ f)) →
    k.keys = (q.map Queue.Ticket.addr).toFinset →
    Views.Built j.left g (left w) → Views.Built j.right h (right w) →
    w.heap = Queue.writeAll (h ∪ (g ∪ (k ∪ f))) q rs →
    ∃ rest, Partition j.left o.x J.points w.heap g rest ∧
      ∀ v, Direction.Done (load j.left o.x (left w)) rest v →
      ∃ other, Partition j.right o.y J.points v.heap h other ∧
        ∀ z, Direction.Done (load j.right o.y (right w)) other z →
          Nonempty (Finish.Anchors d I J p old o.r z.heap ids)

structure Renewed (o : Output j) (w : Store ServedWidth 10)
    (t : Store (16+Wire.Width) 10) : Prop where
  live : ∃ (v z : Direction.State) (rest other : Rows 10),
    Direction.Done (load j.left o.x (left w)) rest v ∧
    Direction.Done (load j.right o.y (right w)) other z ∧
    (∀ i, t.reg (Banks.right 16 Wire.Width (Fin.castAdd W (Banks.right Dispatch.Width W i))) =
      v.reg i) ∧ (∀ i, t.reg (Banks.right 16 Wire.Width (Banks.right (Dispatch.Width+W) W i)) =
      z.reg i)

variable {side : Bool} {p : Point} {L : List Point}
local notation "K" => I.replace side p L

theorem bridge {j : Job I K a} {ids : List ℕ} {u : Store Dispatch.Width 10}
    {f : Fin Front.Width → Word} {n : ℕ} (o : Output j)
    (go : Dispatch.program.Runs u (Banks.store f w.reg w.heap) (Dispatch.cost L.length rs)
      (n+4*L.length+64))
    (done : Dispatch.Done j q rs w) (layout : Layout d old p ids o q rs w) :
    ∃ (v z : Direction.State) (rest other : Rows 10),
      Wire.program.Runs ⟨Wire.args u.reg o.first o.second,u.heap⟩
        (Banks.store (Banks.store (Banks.store f w.reg w.heap).reg v.reg v.heap).reg z.reg z.heap)
        (Wire.cost L.length rs o.first o.second)
        (n+4*L.length+64+4*(o.first.w.size+o.second.w.size)) ∧
      Direction.Done (load j.left o.x (left w)) rest v ∧
      Direction.Done (load j.right o.y (right w)) other z ∧
      Nonempty (Finish.Anchors d I K p old o.r z.heap ids) ∧
      Account o.first o.second w.heap.keys.card z.heap.keys.card := by
  obtain ⟨base,out⟩ := done.result
  obtain ⟨k,g,h,x,y,z,keys,b,c,m,_⟩ := out.views
  obtain ⟨rest,one,two⟩ := layout.parts base k g h x y z keys b c m
  obtain ⟨_,a1⟩ := ready b one
  have first : (Banks.store f w.reg w.heap).reg Wire.src = left w := Banks.right_reg ..
  have last : (Banks.store f w.reg w.heap).reg (Banks.right Front.Width ServedWidth
      (Fin.castAdd Queue.R Dispatch.second)) = right w := Banks.right_reg ..
  obtain ⟨v,z',other,run,oneDone,twoDone,⟨anchors⟩,counts⟩ := Wire.execute
    (a:=o.first) (b:=o.second) (pool:=(K).points) (rest:=rest)
    (post:=fun z => Nonempty (Finish.Anchors d I K p old o.r z.heap ids) ∧
      Account o.first o.second w.heap.keys.card z.heap.keys.card)
    go (by rw [first];exact a1) (by
      rw [first,last]
      intro v good
      obtain ⟨other,part,after⟩ := two _ good
      obtain ⟨extra,r2⟩ := ready c part
      exact ⟨extra,other,r2,fun z hz => ⟨after z hz,by
        have b' := Wire.both a1 good r2 hz
        exact Wire.same_account (a:=o.first) (b:=o.second) (l:=left w) (r:=right w) b'⟩⟩)
  rw [first] at oneDone
  rw [last] at twoDone
  exact ⟨v,z',rest,other,run,oneDone,twoDone,⟨anchors⟩,counts⟩

private theorem stored_heap {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) :
    (Banks.store a b h).heap = h := rfl

theorem run {j : Job I K a} {ids : List ℕ} {u : Store Dispatch.Width 10}
    {f : Fin Front.Width → Word} {n : ℕ} (o : Output j)
    (go : Dispatch.program.Runs u (Banks.store f w.reg w.heap) (Dispatch.cost L.length rs)
      (n+4*L.length+64))
    (done : Dispatch.Done j q rs w) (edit : LegalReplace I side p L)
    (layout : Layout d old p ids o q rs w) :
    ∃ t next ads, Finish.program.Runs
      (Banks.store o.r (Wire.args u.reg o.first o.second) u.heap) t
      (Billing.price L.length (I.report K).length ids.length rs o.first o.second)
      (Billing.peak n L.length (I.report K).length o.first o.second) ∧
      Finish.Result d I K old t next ads ∧ Renewed o w t ∧
      t.heap.keys.card + ids.length + consumed o.first + consumed o.second =
        w.heap.keys.card + Wire.retained o.first + Wire.retained o.second + ads.length := by
  obtain ⟨v,z',rest,other,run,oneDone,twoDone,⟨anchors⟩,counts⟩ := bridge o go done layout
  obtain ⟨t,next,ads,run',result,_,balance',ports⟩ := Finish.run run anchors edit
  refine ⟨t,next,ads,run',result,⟨v,z',rest,other,oneDone,twoDone,?_,?_⟩,?_⟩
  · intro i;rw [ports,Banks.left_reg,Banks.right_reg]
  · intro i;rw [ports,Banks.right_reg]
  rw [stored_heap] at balance'
  exact Wire.combine (a:=o.first) (b:=o.second) (k:=t.heap.keys.card) (m:=ids.length)
    (n:=ads.length) counts balance'

end Tail

end DCH.Unified.Merger.GuardWindowBridge
