module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRange
import Mathlib.Tactic

/-! Logical deletion history and agreement on cut rows. The physical
sweep interleaves these deletions with writes to the locator marks. -/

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


inductive Removed (root : ℕ) (d : Bool) (base : Heap) (orig : List Cut) :
    List Cut → List Cut → Heap → Prop
  | init : Removed root d base orig [] orig base
  | drop {gone left right : List Cut} {h} {c}
      (prev : Removed root d base orig gone (left ++ c::right) h) :
      Removed root d base orig (gone++[c]) (left++right) (CutList.drop h root d left c right)

def agrees (root : ℕ) (cs : List Cut) (g h : Heap) :=
  ∀ i ∈ root :: cs.flatMap Cut.ids, g.lookup i = h.lookup i

theorem Removed.order (m : Removed root d h cs gone left g) :
    (gone++left).Perm cs := by
  induction m with
  | init => exact List.Perm.refl _
  | drop _ ih =>
    rw [List.append_assoc,List.singleton_append]
    exact (List.Perm.append_left _ List.perm_middle.symm).trans ih

theorem Removed.outside (m : Removed root d h cs gone left g)
    (off : i ∉ root :: cs.flatMap Cut.ids) : g.lookup i = h.lookup i := by
  induction m with
  | init => rfl
  | drop prev ih =>
    refine (away ?_).trans ih
    intro inside
    rcases List.mem_cons.mp inside with rfl|hit
    · exact off List.mem_cons_self
    obtain ⟨_,n,key⟩ := List.mem_flatMap.mp hit
    exact off (.tail _ (List.mem_flatMap.mpr ⟨_,prev.order.subset (List.mem_append_right _ n),key⟩))

theorem agrees.update (e : agrees root cs g h) (o : Option ℕ) (j : Fin 10) (w : Word) :
    agrees root cs (updField g o j w) (updField h o j w) := by
  intro i mi
  by_cases p : o = some i
  · subst o;cases lk : h.lookup i <;> simp [updField,e i mi,lk]
  rw [updField_lookup_ne _ _ p,updField_lookup_ne _ _ p,e i mi]

theorem agrees.erase (e : agrees root cs g h) (i : ℕ) :
    agrees root cs (g.erase i) (h.erase i) := by
  intro j m
  by_cases eq : j = i
  · subst j;simp
  rw [Finmap.lookup_erase_ne eq,Finmap.lookup_erase_ne eq,e j m]

theorem agrees.drop (e : agrees root cs g h) (d : Bool) (left right : List Cut) (c : Cut) :
    agrees root cs (CutList.drop g root d left c right) (CutList.drop h root d left c right) := by
  unfold CutList.drop unlinkedCut erasedHead
  apply agrees.erase
  apply agrees.erase
  apply agrees.erase
  apply agrees.update
  unfold bypassCut
  split <;> exact e.update _ _ _

theorem agrees.deep (e : agrees root cs g h) (off : v.addr ∉ root :: cs.flatMap Cut.ids) :
    agrees root cs (Fuse.deep g v) h := by
  intro i mi
  have ne : v.addr ≠ i := fun eq => off (eq.symm ▸ mi)
  exact (updField_lookup_ne _ _ (mt Option.some.inj ne)).trans (e i mi)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
