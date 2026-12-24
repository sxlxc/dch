module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open InitLane (Wide)

def Caps (vs : List Loc) : Option Endpoints → Prop
  | none => vs = []
  | some e => (∃ v ∈ vs, e.start = pins v) ∧ (∃ v ∈ vs, e.stop = pins v) ∧
      after vs = .ptr e.firstNode ∧ before vs = .ptr e.lastNode

variable {vs : List Loc} {t : Wide} {e : Option Endpoints} {k h : Heap} {a b v : Loc}
  {p q u w : Word} {i : ℕ}

theorem caps (ends : Ends t k (vs.map Loc.addr) (vs.map Loc.node) e) : Caps vs e := by
  generalize hl : vs.map Loc.addr = ls at ends
  generalize hn : vs.map Loc.node = ns at ends
  cases ends with
  | empty => exact List.map_eq_nil_iff.mp hl
  | segment _ _ start stop first last =>
    subst ls ns
    obtain ⟨m,n⟩ := end_members start stop first last
    exact ⟨m,n,first_last first last⟩

theorem Caps.away (c : Caps vs e) (l : Avoids i (pins a)) (r : Avoids i (pins b))
    (off : ∀ u ∈ vs, Avoids i (pins u)) :
    (linked h (pins a) (pins b) e).lookup i = h.lookup i := by
  cases e with
  | none => exact join_away h l r
  | some e =>
    obtain ⟨⟨s,ms,eq⟩,⟨t,mt,et⟩,_⟩ := c
    rw [linked,eq,et,join_away _ (off t mt) r,join_away _ l (off s ms)]

theorem Caps.existing (c : Caps vs e) (rd : h.lookup v.node = some (searchRow v p q u w))
    (l : v.node ≠ a.addr) (r : v.node ≠ b.addr) (off : ∀ z ∈ vs, Avoids v.node (pins z)) :
    (linked h (pins a) (pins b) e).lookup v.node = some (searchRow v
      (if v.node = b.node then before (a::vs) else p)
      (if v.node = a.node then after (vs ++ [b]) else q) u w) := by
  cases e with
  | none =>
    have eq : vs = [] := c
    subst vs
    exact join_node rd l r
  | some e =>
    obtain ⟨⟨s,ms,eq⟩,⟨t,mt,et⟩,first,last⟩ := c
    have left : v.node ≠ e.start.loc ∧ v.node ≠ e.start.node := eq.symm ▸ off s ms
    have right : v.node ≠ e.stop.loc ∧ v.node ≠ e.stop.node := et.symm ▸ off t mt
    have ll : before (a::vs) = .ptr e.lastNode := by
      cases vs with
      | nil => contradiction
      | cons => exact last
    have rr : after (vs ++ [b]) = .ptr e.firstNode := by
      cases vs with
      | nil => contradiction
      | cons => exact first
    rw [linked,join_node (join_node rd (a:=pins a) (b:=e.start) l left.1)
      (a:=e.stop) (b:=pins b) right.1 r,ite_eq_right left.2,ite_eq_right right.2,ll,rr]
    rfl

theorem Caps.packet (c : Caps vs e) (nd : (vs.map Loc.node).Nodup)
    {l r pre post : List Loc} (eq : vs = l ++ v :: r)
    (rd : h.lookup v.node = some (searchRow v (before l) (after r) u w))
    (left : Avoids v.node (pins a)) (right : Avoids v.node (pins b))
    (sep : ∀ z ∈ vs, v.node ≠ z.addr) :
    (linked h (pins a) (pins b) e).lookup v.node =
      some (searchRow v (before ((pre ++ [a]) ++ l)) (after (r ++ b :: post)) u w) := by
  cases e with
  | none => have nil : vs = [] := c; simp [eq] at nil
  | some e =>
    obtain ⟨⟨s,ms,es⟩,⟨t,mt,et⟩,first,last⟩ := c
    have x : v.node ≠ e.start.loc := by rw [es];exact sep _ ms
    have y : v.node ≠ e.stop.loc := by rw [et];exact sep _ mt
    subst vs
    rw [linked,join_node (join_node rd (a:=pins a) (b:=e.start) left.1 x)
      (a:=e.stop) (b:=pins b) y right.1,ite_eq_right left.2,ite_eq_right right.2,
      ← after_join nd first,← before_join nd last]
    have back : before (pre ++ [a]) = .ptr a.node := by rw [before,List.getLast?_concat];rfl
    rw [back]
    rfl

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
