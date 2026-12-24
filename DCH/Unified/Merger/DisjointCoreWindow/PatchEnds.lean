module
public import DCH.Unified.Merger.DisjointCoreWindow.PatchFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem)
open MergerReplace.Search (model atAddr)

structure Endpoints where
  firstLoc : ℕ
  lastLoc : ℕ
  firstNode : ℕ
  lastNode : ℕ

def Endpoints.inside (e : Endpoints) (w : Heap) :=
  e.firstLoc ∈ w ∧ e.lastLoc ∈ w ∧ e.firstNode ∈ w ∧ e.lastNode ∈ w

def Endpoints.ready (e : Endpoints) (t : Wide) :=
  t.reg 34 = .ptr e.firstNode ∧ t.reg 4 = .ptr e.lastLoc ∧
    (∃ r, t.heap.lookup e.firstNode = some r ∧ r 7 = .ptr e.firstLoc) ∧
    (∃ r, t.heap.lookup e.lastLoc = some r ∧ r 5 = .ptr e.lastNode)

inductive Ends (t : Wide) (w : Heap) : List ℕ → List ℕ → Option Endpoints → Prop
  | empty (top : t.reg 34 = .nil) : Ends t w [] [] none
  | segment {ls ads : List ℕ} {e : Endpoints} (ready : e.ready t) (mem : e.inside w)
      (start : front ls = .ptr e.firstLoc) (stop : front ls.reverse = .ptr e.lastLoc)
      (left : front ads = .ptr e.firstNode) (right : front ads.reverse = .ptr e.lastNode) :
      Ends t w ls ads (some e)

variable {s : Mem} {t : Wide} {w f : Heap} {vs : List Loc} {ads : List ℕ}

theorem PatchAccess.ends {ys}
    (a : PatchAccess s f vs ads)
    (bk : IncidentLane.Book s.heap t.heap (t.reg 4) ys) (order : ys.map Prod.fst = vs.reverse)
    (head : t.reg 34 = s.reg 10) (sub : ∀ j ∈ s.heap.keys, j ∉ f → j ∈ w) :
    ∃ e, Ends t w (vs.map Loc.addr) ads e := by
  have top := head.trans a.start
  have bot := book_head bk
  rw [order,List.map_reverse] at bot
  have len := a.len
  have loc (j) (m : j ∈ vs.map Loc.addr) (lk : j ∈ s.heap) : j ∈ w := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact sub _ (Finmap.mem_keys.mpr lk) (a.locOut _ mv)
  have node (j) (m : j ∈ ads) : j ∈ w := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp m
    have lt : i < (model (vs.map Loc.point)).length := by simpa [model,← len] using hi
    have lk := a.search.nodeRow i lt
    rw [show atAddr ads i = j by simp [atAddr,hi,eq]] at lk
    exact sub _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)) (a.nodeOut _ m).1
  cases vs with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero len] at top ⊢
    exact ⟨none,.empty top⟩
  | cons v vs =>
    cases ads with
    | nil => simp at len
    | cons i ads =>
      have first := a.search.nodeRow 0 (by simp [model])
      have pairs := a.paired
      have last := List.forall₂_reverse_iff.mpr pairs
      have mem : v.addr ∈ s.heap := by
        cases pairs with
        | cons h _ => obtain ⟨_,lk,_⟩ := h;exact Finmap.mem_of_lookup_eq_some lk
      obtain ⟨q,read,tag⟩ := book_keep bk first
      generalize l : ((v::vs).map Loc.addr).reverse = ls at last bot ⊢
      generalize n : (i::ads).reverse = ns at last ⊢
      cases last with
      | nil => simp at n
      | @cons j k js ks pair _ =>
        obtain ⟨_,lk,ptr⟩ := pair
        obtain ⟨r,get,eq⟩ := book_keep bk lk
        have mj : j ∈ (v::vs).map Loc.addr := List.mem_reverse.mp (by rw [l];exact List.mem_cons_self)
        have mk : k ∈ i::ads := List.mem_reverse.mp (by rw [n];exact List.mem_cons_self)
        refine ⟨some ⟨v.addr,j,i,k⟩,.segment
          ⟨top,bot,⟨q,read,tag 7 (by decide)⟩,r,get,(eq 5 (by decide)).trans ptr⟩
          ⟨loc _ List.mem_cons_self mem,loc _ mj (Finmap.mem_of_lookup_eq_some lk),
            node _ List.mem_cons_self,node _ mk⟩ rfl ?_ rfl ?_⟩
        · rw [l];rfl
        rw [n];rfl

end DCH.Unified.Merger.DisjointCoreWindow
