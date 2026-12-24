module
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Split sepKeys)

/-- Isolate one owned component and retain the right to replace it
by another representation with exactly the same domain. -/
def Focus (P Q : Heap → Prop) (h : Heap) : Prop :=
  ∃ a f, Split h a f ∧ Q a ∧ ∀ z : Heap, z.keys = a.keys → Q z → P (z ∪ f)

variable {h a b : Heap} {P Q S : Heap → Prop}

private theorem focus_right (part : Split h a b) (tail : Focus S Q b)
    (put : ∀ z : Heap, z.keys = b.keys → S z → P (a ∪ z)) : Focus P Q h := by
  obtain ⟨g,f,cut,own,back⟩ := tail
  have sep := part.sep
  rw [cut.eq] at sep
  obtain ⟨ag,af⟩ := rows_disjoint_union_right.mp sep
  refine ⟨g,a ∪ f,⟨by rw [part.eq,cut.eq,← Finmap.union_assoc,rows_union_comm ag,
    Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ag,cut.sep⟩⟩,own,?_⟩
  intro z eq valid
  rw [← Finmap.union_assoc,rows_union_comm (sepKeys eq (rows_disjoint_comm ag)),Finmap.union_assoc]
  exact put _ (by rw [cut.eq,Finmap.keys_union,Finmap.keys_union,eq]) (back _ eq valid)

private theorem focus_child {d : Destructor 33} {kids : Fields 33} {j : Fin 10} {r : Row}
    (own : (Fields.child j d kids).owns r h)
    (go : ∀ g, kids.owns r g → Focus (kids.owns r) Q g) :
    Focus ((Fields.child j d kids).owns r) Q h := by
  obtain ⟨a,b,eq,sep,first,tail⟩ := own
  exact focus_right ⟨eq,sep⟩ (go b tail) fun z keys last =>
    ⟨a,z,rfl,rows_disjoint_comm (sepKeys keys (rows_disjoint_comm sep)),first,last⟩

private theorem focus_here {d : Destructor 33} {kids : Fields 33} {j : Fin 10} {r : Row}
    (own : (Fields.child j d kids).owns r h) :
    Focus ((Fields.child j d kids).owns r) (d.owns (r j)) h := by
  obtain ⟨a,b,eq,sep,first,tail⟩ := own
  exact ⟨a,b,⟨eq,sep⟩,first,fun z keys now => ⟨z,b,rfl,sepKeys keys sep,now,tail⟩⟩

private theorem focus_children {r : Row} (own : children.owns r h) (side : Bool) :
    Focus (children.owns r) (search.owns (r (if side then 3 else 2))) h := by
  apply focus_child own
  intro _ a
  apply focus_child a
  intro _ b
  apply focus_child b
  intro _ c
  apply focus_child c
  intro _ e
  cases side
  · exact focus_here e
  apply focus_child e
  intro _ g
  exact focus_here g

theorem focus_search {x : Data} {root : ℕ} (g : Graph x root h) (side : Bool) :
    Focus (core.owns (.ptr root)) (search.owns (front ((x.lane side).map Loc.node))) h := by
  have own : Chain children 9 (.ptr root) h := g.partition
  have head := g.header
  cases own with
  | @cons _ r a b child rest fresh sep =>
    have lk := rightRead sep (Finmap.lookup_insert b (a:=root) (b:=r))
    obtain rfl := Option.some.inj (lk.symm.trans head)
    obtain ⟨k,f,cut,old,back⟩ := focus_children child side
    have dis := sep
    rw [cut.eq] at dis
    obtain ⟨kg,fg⟩ := rows_disjoint_union_left.mp dis
    have eq : headerRow x (if side then 3 else 2) = front ((x.lane side).map Loc.node) := by
      cases side <;> rfl
    rw [eq] at old back
    refine ⟨k,_,⟨by rw [cut.eq,Finmap.union_assoc],
      rows_disjoint_union_right.mpr ⟨cut.sep,kg⟩⟩,old,?_⟩
    intro z keys now
    rw [← Finmap.union_assoc]
    exact Chain.cons (back _ keys now) rest fresh
      (rows_disjoint_union_left.mpr ⟨sepKeys keys kg,fg⟩)

end DCH.Unified.Merger.DisjointCoreFront
