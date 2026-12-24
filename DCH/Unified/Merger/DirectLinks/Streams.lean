module

public import DCH.Unified.Merger.DirectLinks.Ground
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
open FingerTree24Mut (Item)
open Paint (start Stream)

def Run (h : Rows 10) (f : Fin 10) (endPtr : Word) : List ℕ → Prop
  | [] => True
  | i::is => (∃ r, h.lookup i = some r ∧ r f = Arena.front is endPtr) ∧ Run h f endPtr is

variable {h g : Rows 10} {xs : List Site} {w : Word} {f : Fin 10}
    {ads : List ℕ} {items : List Item} {p i j : ℕ}

theorem first {w : Word} (sp : Spine 4 g w ads) : w = Search.front ads := by
  cases ads with
  | nil => exact sp
  | cons => exact sp.1

theorem run_of_spine (sp : Spine 4 g w (ads ++ [i,j])) (sub : Seed.Contains g h) :
    Run h 4 (.ptr i) ads := by
  induction ads generalizing w with
  | nil => trivial
  | cons a ads ih =>
    obtain ⟨_,r,lk,tl⟩ := sp
    refine ⟨⟨_,sub _ _ lk,(first tl).trans ?_⟩,ih tl⟩
    cases ads <;> rfl

theorem run_of_tree (tree : Splitter.OpenShape w items p g) (sub : Seed.Contains g h) :
    Run h 1 .nil (items.map Item.addr) ∧ ∀ i ∈ items.map Item.addr, i ∈ g := by
  have sp : Arena.SpineAt (F:=8) 1 g (items.map Item.addr) := by
    cases tree with
    | empty => trivial
    | live model =>
      obtain ⟨_,_,_,rfl,_,_,_,_,dll,_⟩ := model
      exact dll.toSpineAt
  generalize items.map Item.addr = as at sp ⊢
  clear tree
  induction as with
  | nil => exact ⟨trivial,by simp⟩
  | cons a as ih =>
    obtain ⟨⟨r,lk,n⟩,tl⟩ := sp
    obtain ⟨path,mem⟩ := ih tl
    refine ⟨⟨⟨_,sub _ _ lk,n⟩,path⟩,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.mem_of_lookup_eq_some lk
    exact mem _ m

theorem stream (path : Path h xs) (bare : ∀ a ∈ xs, Paint.Bare h a)
    (ns : Run h 4 w (xs.map Site.node)) (ls : Run h 1 .nil (xs.map Site.leaf)) :
    Stream h w xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r,l,e⟩,tl⟩ := ns
    obtain ⟨⟨v,k,z⟩,rest⟩ := ls
    refine ⟨bare _ (.head _),path.1,⟨r,l,e.trans ?_⟩,⟨v,k,z.trans ?_⟩,
      ih path.2 (fun _ m => bare _ (.tail _ m)) tl rest⟩
    all_goals cases xs <;> rfl

theorem split_four {n : ℕ} (length : ads.length = n+4) :
    ∃ i j ns k l, ads = i::j::ns ++ [k,l] ∧ ns.length = n := by
  obtain _|⟨i,_|⟨j,tail⟩⟩ := ads <;> try simp at length
  have len : tail.length = n+2 := by omega
  rcases e : tail.reverse with _|⟨l,_|⟨k,bs⟩⟩ <;>
    have u : tail.reverse.length = tail.length := List.length_reverse <;> rw [e] at u <;> simp at u <;> try omega
  refine ⟨i,j,bs.reverse,k,l,?_,by rw [List.length_reverse];omega⟩
  have v := congrArg List.reverse e
  simp at v
  simp [v]

end Start

end DCH.Unified.Merger.DirectLinks
