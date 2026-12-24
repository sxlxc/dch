module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLogical
import Mathlib.Tactic

/-! Inventory of the logical heap between deletion and the fresh cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

theorem Removed.domain (del : Removed root d h cs gone left g) :
    i ∈ g ↔ i ∈ h ∧ i ∉ gone.flatMap Cut.ids := by
  induction del with
  | init => simp
  | @drop gone left right h' c _ ih =>
    have eq : (bypassCut h' root d (left.map Cut.addr).getLast?
        (right.map Cut.addr).head?).keys = h'.keys := by
      unfold bypassCut
      split <;> simp
    rw [←Finmap.mem_keys,CutList.drop,unlinkedCut,erasedHead,Finmap.keys_erase,
      Finmap.keys_erase,Finmap.keys_erase,updField_keys,eq]
    simp only [Finset.mem_erase,Finmap.mem_keys,ih,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Cut.ids,List.mem_append,List.mem_cons,List.not_mem_nil]
    tauto

theorem Removed.pool (del : Removed root d h (x.cuts d) gone cs k) :
    ((Chord.pool (discard x d cs)) ++ gone).Perm (Chord.pool x) := by
  have p := List.perm_append_comm.trans del.order
  cases d with
  | false =>
    have e := List.Perm.append_left cs
      (List.perm_append_comm (l₁:=x.cuts true) (l₂:=gone))
    exact (show (cs++x.cuts true++gone).Perm (cs++gone++x.cuts true) by
      simpa only [List.append_assoc] using e).trans (p.append_right _)
  | true =>
    exact (show (x.cuts false++cs++gone).Perm (x.cuts false++x.cuts true) by
      rw [List.append_assoc];exact p.append_left _)

theorem Removed.ids (del : Removed root d h (x.cuts d) gone cs k) :
    ((discard x d cs).ids root ++ gone.flatMap Cut.ids).Perm (x.ids root) := by
  let Q := x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node
  let A := x.both.flatMap SiteData.ids
  let C := (Chord.pool (discard x d cs)).flatMap Cut.ids
  let B := gone.flatMap Cut.ids
  have p : (C++B).Perm ((Chord.pool x).flatMap Cut.ids) := by
    simpa only [List.flatMap_append] using del.pool.flatMap_right Cut.ids
  have q : ((Q++C++A)++B).Perm ((Q++(C++B))++A) := by
    simp only [List.append_assoc]
    exact (List.perm_append_comm.append_left C).append_left Q
  exact (q.trans ((p.append_left Q).append_right A)).cons _

theorem Model.inventory (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) :
    ((discard x d cs).ids root).Nodup ∧
      (∀ i ∈ (discard x d cs).ids root, i ∈ k) ∧
      ((discard x d cs).ids root).Disjoint (gone.flatMap Cut.ids) := by
  have perm := m.removed.ids
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr a.unique)
  have off : ((discard x d cs).ids root).Disjoint (gone.flatMap Cut.ids) :=
    fun {_} old del => nd.2.2 _ old _ del rfl
  exact ⟨nd.1,fun i n => m.removed.domain.mpr
    ⟨a.live i (perm.subset (List.mem_append_left _ n)),off n⟩,off⟩

theorem Model.survivor (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (mu : u ∈ (discard x d cs).cuts b) (mv : v ∈ vs) :
    v.shortcut ≠ some u.addr := by
  intro mark
  have hit := (Cut.addr_sub _).subset (m.covered v mv _ mark)
  have old : u.addr ∈ (discard x d cs).ids root :=
    cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mu,List.mem_cons_self⟩)
  exact (m.inventory a).2.2 old hit

theorem Model.previous (m : Model x h root d l r vs gone cs k c g)
    (mu : u ∈ (discard x d cs).cuts b) : u ∈ x.cuts b := by
  change u ∈ (if d = b then cs else x.cuts b) at mu
  split at mu
  next eq => subst b;exact m.removed.order.subset (List.mem_append_right _ mu)
  exact mu

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
