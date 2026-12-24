module
public import DCH.Unified.Merger.DisjointCoreBack.Bands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open PerturbCmp Overlay DisjointCoreCreate Archive

def Plan.segment (p : Plan) (b : Bool) := if b then p.east else p.west

namespace Regions

variable {A B : List Point} {t : Params} {G : Finset Shortcut}
  {chain : A = UpperChain A.toFinset}

abbrev Piece (B : List Point) (G : Finset Shortcut) (chain : A = UpperChain A.toFinset) :=
  HeldSegment B.toFinset G (storedRows A chain)

def Agrees (t : Params) (z : Piece B G chain) (rows : List SiteData) :=
  aligned t z.cells rows ∧ SiteBand.Tiling (discretize B.toFinset G)
    z.a.point.1 z.b.point.1 (cellBands z.cells)

def Block (t : Params) (pieces : List (Piece B G chain)) (ss : List SiteData) :=
  ∃ groups : List (List SiteData), groups.flatten = ordinary ss ∧ pieces.Forall₂ (Agrees t) groups

theorem Block.append {l r : List (Piece B G chain)} {p q : List SiteData}
    (a : Block t l p) (b : Block t r q) : Block t (l++r) (p++q) := by
  obtain ⟨u,eq,left⟩ := a
  obtain ⟨v,ev,right⟩ := b
  refine ⟨u++v,by rw [List.flatten_append,eq,ev,ordinary,ordinary,ordinary,List.filter_append],?_⟩
  clear eq
  induction left with
  | nil => exact right
  | cons m _ ih => exact .cons m ih

/-- The central group may include the re-certified ends of the exterior runs. -/
structure Splice (z : Segment) (t : Params) (A B : List Point) (G : Finset Shortcut)
    (ss : List SiteData) : Prop where
  pieces : ∃ (chain : A = UpperChain A.toFinset) (l m r : List (Piece B G chain))
      (left west fresh east right : List SiteData),
    ss = left ++ (west ++ fresh ++ east) ++ right ∧
    fresh.map SiteData.addr = z.fresh.map SiteData.addr ∧
    ((left ++ west).map SiteData.addr).getLast? = z.pre ∧
    ((east ++ right).map SiteData.addr).head? = z.post ∧
    l.map Seeding.columns ++ m.map Seeding.columns ++ r.map Seeding.columns = realBands A B ∧
    Block t l left ∧ Block t m (west ++ fresh ++ east) ∧ Block t r right

theorem Splice.certified {z : Segment} {ss : List SiteData} (a : Splice z t A B G ss) :
    Certified t A B G (ordinary ss) := by
  obtain ⟨c,l,m,r,_,_,_,_,_,rfl,_,_,_,bands,out,mid,tail⟩ := a.pieces
  obtain ⟨groups,eq,cert⟩ := (out.append mid).append tail
  exact ⟨c,l++m++r,groups,by rw [List.map_append,List.map_append,bands],eq,cert⟩

end Regions

end DCH.Unified.Merger.DisjointCoreBack
