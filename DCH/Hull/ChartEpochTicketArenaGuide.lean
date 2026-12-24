module

public import DCH.Hull.ChartEpochTicketArenaSelection
import Mathlib.Tactic

/-! Link the exact revived list to the stored nodes and payloads used by the sweep. -/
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


abbrev Row := Fin 6 → Word

def extra (tag : Word) (p : Point) : List Point := if tag=.scalar 1 then [p] else []

inductive Guide (h : HeapFrame.Rows 6) : Word → List Point → ℕ → Prop where
  | nil : Guide h .nil [] 0
  | node {i a : ℕ} {r v : Row} {p : Point} {xs ys : List Point} {l n : ℕ}
      (read : h.lookup i=some r) (ptr : r 1=.ptr a) (payload : h.lookup a=some v)
      (x : v 0=.scalar p.1) (y : v 1=.scalar p.2)
      (left : Guide h (r 2) xs l) (right : Guide h (r 3) ys n) :
      Guide h (.ptr i) (ys++xs++extra (v 2) p) (n+l+1)

def Includes (h k : HeapFrame.Rows 6) := ∀i∈h,k.lookup i=h.lookup i

theorem Includes.get (old : Includes h k) {r : Row} (rd : h.lookup i=some r) :
    k.lookup i=some r :=
  (old i (Finmap.mem_of_lookup_eq_some rd)).trans rd

theorem Guide.more (was : Guide h w ps n) (old : Includes h k) : Guide k w ps n := by
  induction was with
  | nil => exact .nil
  | node rd ptr payload x y _ _ il ir => exact .node (old.get rd) ptr (old.get payload) x y il ir

theorem guide (valid : Valid h s (flags P R) n d b) (t : Tree)
    (stored : Columns.TreeMachine.Stored (Arena.project h) t) (refs : References d.ids t) :
    Guide h (root t) ((raw d t).filter (·∈R)) (raw d t).length := by
  induction stored with
  | nil => exact .nil
  | @node c l v r rd _ _ il ir =>
    obtain ⟨⟨a,inside,data⟩,refL,refR⟩ := refs
    have payload := valid.tree.model.rows _ inside
    rw [Arena.project_lookup] at rd payload
    obtain ⟨row,hit,words⟩ := Option.map_eq_some_iff.mp rd
    obtain ⟨card,at_,vals⟩ := Option.map_eq_some_iff.mp payload
    have lnk : row 1=.ptr a := (congrFun words 1).trans data
    have left : row 2=root l := congrFun words 2
    have right : row 3=root r := congrFun words 3
    have x : card 0=.scalar (d.coord a).1 := congrFun vals 0
    have y : card 1=.scalar (d.coord a).2 := congrFun vals 1
    have tag : card 2=encode a (flags P R (d.coord a)) :=
      (congrFun vals 2).trans (valid.words a inside)
    have out : extra (card 2) (d.coord a)=[d.coord a].filter (·∈R) := by
      by_cases yes : d.coord a∈R
      · simp [extra,tag,TicketTree.Flags.encode,flags,yes]
      by_cases no : d.coord a∈P <;> simp [extra,tag,TicketTree.Flags.encode,flags,yes,no]
    rw [raw,data,List.filter_append,List.filter_append,List.length_append,List.length_append]
    have ok := Guide.node hit lnk at_ (p:=d.coord a) x y (left.symm ▸ il refL) (right.symm ▸ ir refR)
    rw [out] at ok
    exact ok

theorem ready (ok : TicketTree.Flags.State h s (flags P R) n) :
    ∃xs m,Guide h (s.reg 0) xs m ∧ m≤n ∧ xs.Nodup ∧ xs.toFinset=R := by
  obtain ⟨d,b,valid⟩ := ok
  obtain ⟨short,uniq,eq⟩ := selected valid
  have index := valid.tree.model.index
  have root_ : s.reg 0=root d.tree := valid.tree.root_
  exact ⟨_,_,root_.symm ▸ guide valid _ index.stored index.references,short,uniq,eq⟩

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
