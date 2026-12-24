module
public import DCH.Unified.Merger.SpineFront.BuildPacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath CutList
open TaggedLane SymbolicApply
open DCH.JoinDelete.Physical (Directory)

def Metadata (h : Heap) (d : Bool) (v : Loc) :=
  ∃ row, h.lookup v.addr = some row ∧ row 0 = optPtr v.base ∧
    row 4 = TieBookWrapper.bit d ∧ row 5 = .ptr v.node

def DCell (h : Heap) (i : ℕ) (p n : Word) :=
  ∃ row, h.lookup i = some row ∧ row 1 = n ∧ row 3 = p

def backPtr (ls : List ℕ) := optPtr ls.getLast?

def DLinks (h : Heap) (xs : List ℕ) :=
  ∀ l i r, xs = l ++ i::r → DCell h i (backPtr l) (front r)

structure PacketFields (h : Heap) (b : Bool) (vs : List Loc) : Prop where
  unique : (vs.map Loc.addr).Nodup
  links : DLinks h (vs.map Loc.addr)
  rows : ∀ v ∈ vs, ∃ row, h.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
    row 0 = optPtr v.base ∧ row 4 = TieBookWrapper.bit b ∧ row 5 = .ptr v.node
  info : ∀ v ∈ vs, v.side = b ∧ (v.base = none ↔ v.virtual = true) ∧
    h.lookup v.cache = some (cacheRow v)
  blank : ∀ v ∈ vs, ∃ row, h.lookup v.addr = some row ∧ row 8 = .nil ∧ row 9 = .nil

open DisjointCoreCreate.IndexLane
theorem vacant_links {h : Heap} {vs : List Loc} {p : Word} (a : Vacant h p vs)
    (l : List ℕ) (i : ℕ) (r : List ℕ) (e : vs.map Loc.addr = l ++ i::r) :
    DCell h i (if l = [] then p else backPtr l) (front r) := by
  induction vs generalizing p l with
  | nil => simp at e
  | cons v vs ih =>
    obtain ⟨⟨_,rd,n,b,_⟩,tail⟩ := a
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨_,rd,n,b⟩
    | cons j l =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      have link := ih tail l eq
      cases l <;> exact link

open IncidentLane
theorem packet_links {s : TieBookWrapper.Mem} {f h g k : Heap} {vs : List Loc} {ads : List ℕ}
    {ys : List (Loc × IncidentRec)} {w : Word} {owner : TaggedPoint → Word}
    (acc : PatchAccess s f vs ads) (bk : Book s.heap h w ys)
    (res : Committed h g owner (packed vs ads)) (part : Split g k f) :
    DLinks k (vs.map Loc.addr) := by
  intro l i r e
  have hit : i ∈ vs.map Loc.addr := by simp [e]
  have hit' := hit
  rw [← (packed_maps acc.len).1] at hit'
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hit'
  obtain ⟨v,mv,_,_,rfl⟩ := packed_mem mu
  obtain ⟨_,lk,n,b⟩ := vacant_links acc.vacant l _ r e
  obtain ⟨_,rd,fields⟩ := book_keep bk lk
  obtain ⟨_,old,new⟩ := res.locs _ mu
  cases Option.some.inj (old.symm.trans rd)
  have prev : (if l = [] then Word.nil else backPtr l) = backPtr l := by cases l <;> rfl
  exact ⟨_,unframe part new (acc.locOut v mv),(fields 1 (by decide)).trans n,
    (fields 3 (by decide)).trans (b.trans prev)⟩

theorem packed_node {h : Heap} {vs : List Loc} {ads : List ℕ}
    (paired : List.Forall₂ (fun i j => ∃ r, h.lookup i = some r ∧ r 5 = .ptr j)
      (vs.map Loc.addr) ads) {v} (mv : v ∈ packed vs ads) :
    ∃ r, h.lookup v.addr = some r ∧ r 5 = .ptr v.node := by
  induction vs generalizing ads with
  | nil => simp [packed] at mv
  | cons q qs ih =>
    cases ads with
    | nil => simp [packed] at mv
    | cons i js =>
      obtain ⟨head,tail⟩ := List.forall₂_cons.mp paired
      rcases List.mem_cons.mp mv with rfl|m
      · exact head
      exact ih tail m

end DCH.Unified.Merger.SpineFront
