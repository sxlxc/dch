module

public import DCH.Incremental.PatchModel
import Mathlib.Tactic

/-! Framing and catalog extension across a sequence of upper-chain edits. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Columns.TreeMachine
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev NativeTree := Columns.TreeMachine.Tree

structure Change (h : Heap 4) (ids : Finset ℕ) (read : Word → Nbr) (t : NativeTree)
    (k : Heap 4) (js : Finset ℕ) (g : Word → Nbr) (w : NativeTree) : Prop where
  chain : Chain k js g w
  inclusion : ids⊆js
  agreement : handlesRead ids g read
  frame : ∀ i∉names t,i∈h.keys → k.lookup i=h.lookup i ∧ i∉names w
  catalog_frame : ∀ i∉names t,i∈h.keys → i∉ids → i∉js

theorem Change.refl {h ids read t} (c : Chain h ids read t) : Change h ids read t h ids read t :=
  ⟨c,Finset.Subset.refl _,fun _ _ => rfl,fun _ ne _ => ⟨rfl,ne⟩,fun _ _ _ miss => miss⟩

theorem Change.trans {h i f t k j g w m d p s} (a : Change h i f t k j g w)
    (b : Change k j g w m d p s) : Change h i f t m d p s := by
  refine ⟨b.chain,a.inclusion.trans b.inclusion,fun x hx => (b.agreement x (a.inclusion hx)).trans (a.agreement x hx),?_,?_⟩
  all_goals intro x ne live
  all_goals obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  all_goals obtain ⟨one,apart⟩ := a.frame x ne live
  · obtain ⟨two,final_⟩ := b.frame x apart (Finmap.mem_of_lookup_eq_some (one.trans rd))
    exact ⟨two.trans one,final_⟩
  · exact fun miss => b.catalog_frame x apart (Finmap.mem_of_lookup_eq_some (one.trans rd)) (a.catalog_frame x ne live miss)

theorem Change.handle {h i f t k j g w} (a : Change h i f t k j g w) {x o}
    (known : Handle i f x o) : Handle j g x o := by
  cases o with
  | none => exact known
  | some v =>
    obtain ⟨⟨addr,mem,rfl⟩,val⟩ := known
    exact ⟨⟨_,a.inclusion mem,rfl⟩,(a.agreement addr mem).trans val⟩

theorem Publication.change {h ids read t v u w a} (pub : Publication h ids read t v u w a) (cat : Catalog h ids read) :
    Change h ids read t u.heap (insert a ids) (extendRead read a v) w :=
  ⟨pub.chain,Finset.subset_insert ..,extend_agrees read v (fun m => pub.fresh (cat.live m)),pub.preserved,
    fun _ _ live miss hi => (Finset.mem_insert.mp hi).elim (fun eq => pub.fresh (eq ▸ live)) miss⟩

theorem Publication.handle {h ids read t v u w a} (pub : Publication h ids read t v u w a) :
    Handle (insert a ids) (extendRead read a v) (u.reg 16) (some v) :=
  ⟨⟨a,Finset.mem_insert_self ..,pub.addr⟩,pub.addr ▸ Function.update_self ..⟩

end DCH.Incremental.NeighborPayload
