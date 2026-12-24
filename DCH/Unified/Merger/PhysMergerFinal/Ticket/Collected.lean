module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.WireLoop
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Solve
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventHeap
import Mathlib.Tactic

/-! Collecting with distinct dividers relinks every event and preserves all fields used by the search and crossing publication. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge Schedule CrossingWire DisjointCoreBack DisjointCoreTwoPhase
open Bridge (Located)

variable {x : Data} {h : Heap} {pool : Finset Point}
  {item : Event} {τ : Params} {es : Entries} {g : Heap}
  {xs ys : List Event}

theorem relink_valid (a : Schedule.Valid h pool es item) (ys : List Event) :
    Schedule.Valid h pool es (Emit.relink item ys) :=
  ⟨a.search,a.start,a.divider,a.ul,a.uh,a.vl,a.vh⟩

theorem relink_located (a : Located x item τ) (ys : List Event) :
    Located x (Emit.relink item ys) τ := by
  obtain ⟨d,l,r,b,c,pos,rest⟩ := a
  exact ⟨d,l,r,b,c,⟨pos.left,pos.right⟩,rest⟩

theorem linked_origin (m : item ∈ Emit.collect xs ys) :
    item ∈ ys ∨ ∃ e ∈ xs, ∃ p, item = Emit.relink e p := by
  induction xs generalizing ys with
  | nil => exact .inl m
  | cons e xs ih =>
    rcases ih m with m|⟨a,ma,p,eq⟩
    · have sub : Emit.push e ys ⊆ Emit.relink e ys :: ys := by
        cases ys with
        | nil => exact List.Subset.refl _
        | cons h t =>
          rw [Emit.push,Emit.cons];split
          · exact List.subset_cons_of_subset _ (List.Subset.refl _)
          exact List.Subset.refl _
      rcases List.mem_cons.mp (sub m) with eq|old
      · exact .inr ⟨_,List.mem_cons_self,_,eq⟩
      exact .inl old
    exact .inr ⟨a,.tail _ ma,_,eq⟩

theorem from_collect (m : item ∈ Emit.collect xs []) :
    ∃ e ∈ xs, ∃ p, item = Emit.relink e p := (linked_origin m).resolve_left (by simp)

theorem collected (slots : (xs.map Event.slot ++ ys.map Event.slot).Nodup)
    (sep : (dividers xs ++ dividers ys).Nodup)
    (key : ∀ x ∈ xs, x.row 2 = .ptr x.query.sep)
    (acc : QueueRows (eventHeap ys) ys) :
    dividers (Emit.collect xs ys) = (dividers xs).reverse ++ dividers ys ∧
    QueueRows (eventHeap (Emit.collect xs ys)) (Emit.collect xs ys) := by
  induction xs generalizing ys with
  | nil => exact ⟨rfl,acc⟩
  | cons e xs ih =>
    have row := key e List.mem_cons_self
    have diff : e.query.sep ∉ dividers ys :=
      fun m => (List.nodup_cons.mp sep).1 (List.mem_append_right _ m)
    have off : e.slot ∉ eventHeap ys := by
      rw [←Finmap.mem_keys,eventHeap_keys,List.mem_toFinset]
      exact fun m => (List.nodup_cons.mp slots).1 (List.mem_append_right _ m)
    let z := Emit.relink e ys
    have at_ : z.row 2 = .ptr e.query.sep := row
    have push : Emit.push e ys = z :: ys := by
      cases ys with
      | nil => rfl
      | cons y ys =>
        have ne : z.row 2 ≠ y.row 2 :=
          fun eq => diff (List.mem_map.mpr ⟨y,List.mem_cons_self,
            Word.ptr.inj (acc.2.1.symm.trans (eq.symm.trans at_))⟩)
        exact ite_eq_right ne
    have add : QueueRows (eventHeap (z::ys)) (z::ys) := by
      refine ⟨Finmap.lookup_insert _,at_,by simp [z,Emit.relink],acc.move ?_⟩
      intro i r rd
      have ne : i ≠ z.slot := fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some rd)
      exact (Finmap.lookup_insert_of_ne _ ne).trans rd
    obtain ⟨rev,all⟩ := ih (ys:=z::ys)
      (List.perm_middle.nodup_iff.mpr slots) (List.perm_middle.nodup_iff.mpr sep)
      (fun _ m => key _ (.tail _ m)) add
    rw [Emit.collect,push]
    refine ⟨rev.trans ?_,all⟩
    rw [show dividers (e::xs) = e.query.sep :: dividers xs from rfl,List.reverse_cons,List.append_assoc]
    rfl

theorem collected_queue (slots : (xs.map Event.slot).Nodup) (sep : (dividers xs).Nodup)
    (key : ∀ x ∈ xs, x.row 2 = .ptr x.query.sep) :
    dividers (Emit.collect xs []) = (dividers xs).reverse ∧
    QueueRows (eventHeap (Emit.collect xs [])) (Emit.collect xs []) := by
  simpa only [List.append_nil,show dividers [] = [] by rfl] using
    (collected (xs:=xs) (ys:=[]) (by simpa using slots)
      (by rw [show dividers [] = [] by rfl,List.append_nil];exact sep) key trivial)

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
