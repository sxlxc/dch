module

public import DCH.Parametric.TicketTreeFlagsState
public import DCH.Hull.ChartGrowthStore
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! All revived coordinates are reachable exactly once through the physical flag tree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
open PointerMachine HeapFrame
open Parametric.Outer.Catalog hiding Tree
open TicketTree TicketTree.Flags
open Columns.TreeMachine Cslib.Algorithms.Lean RBTree
open scoped Classical

variable {h k : HeapFrame.Rows 6} {b : TicketBook} {d : TicketTree.Directory} {s : Wide}
  {P R : Finset Point} {n m i : ℕ} {p : Point} {w : Word} {ps qs : List Point}

def raw (d : TicketTree.Directory) : Tree → List Point
  | .nil => []
  | .node _ l v r => raw d r ++ raw d l ++ [ofLex (d.read v.data).1]

theorem length (d : TicketTree.Directory) (t : Tree) :
    (raw d t).length=(contents d.read t).size := by
  induction t with
  | nil => rfl
  | node c l v r il ir =>
    rw [raw,List.length_append,List.length_append,il,ir]
    simp only [contents,RBNode.map,RBNode.size,List.length_singleton]
    omega

theorem contains (d : TicketTree.Directory) (t : Tree) {key : Key} {x : Data}
    (found : (contents d.read t).find? (fun y => compare key y.1)=some x) :
    ofLex x.1∈raw d t := by
  induction t with
  | nil => contradiction
  | node c l v r il ir =>
    rw [contents,RBNode.map,RBNode.find?] at found
    rw [raw]
    split at found
    · exact List.mem_append_left _ (List.mem_append_right _ (il found))
    · exact List.mem_append_left _ (List.mem_append_left _ (ir found))
    · cases found
      simp

theorem domain (rep : TicketTree.At (Arena.project h) d b) (known : p∈b.domain) :
    p∈raw d d.tree := by
  obtain ⟨a,at_⟩ := known
  unfold RBMap.find? at at_
  cases e : b.index.findEntry? (toLex p) with
  | none => rw [e] at at_;contradiction
  | some x =>
    have key : toLex p=x.1 := compare_eq_iff_eq.mp (RBMap.findEntry?_some_eq_eq e)
    rw [←rep.query_eq] at e
    exact (show ofLex x.1=p from (congrArg ofLex key).symm) ▸ contains d d.tree e

theorem selected (valid : Valid h s (flags P R) n d b) :
    let xs := raw d d.tree
    xs.length≤n ∧ (xs.filter (·∈R)).Nodup ∧ (xs.filter (·∈R)).toFinset=R := by
  let xs := raw d d.tree
  have rep := valid.tree.model
  have inside : d.ids.image d.coord⊆xs.toFinset := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (domain rep (valid.one.named _ hi))
  have size := Finset.card_le_card inside
  rw [Finset.card_image_of_injOn (fun i hi l hl eq => valid.one.unique _ hi _ hl eq),rep.count] at size
  have short : xs.length≤b.next := by rw [show xs=raw d d.tree from rfl,length,rep.model];exact b.size
  have uniq : xs.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(xs : Multiset Point))).mp
    (le_antisymm (List.toFinset_card_le xs) (short.trans size))
  refine ⟨short.trans valid.tickets,uniq.filter _,?_⟩
  ext p
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro hp
  obtain ⟨i,hi,e⟩ := valid.known p (by simp [flags,hp])
  exact domain rep (e ▸ valid.one.named _ hi)

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
