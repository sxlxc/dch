module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSources
public import DCH.Merger.CreateWindowColumns
public import DCH.Merger.CreateRetainSite
import Mathlib.Tactic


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

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open CreateShortcuts Set
variable {N : Finset Shortcut}

private def transfer_point (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (new_ : ∀ k ∈ N, k.Local (upperClosure S) (upperClosure T))
    (c : PointCertificate S T H)
    (l : c.left ∈ frontier (clippedRegion (upperClosure T) N))
    (r : c.right ∈ frontier (clippedRegion (upperClosure T) N)) : PointCertificate S T N :=
  c.withExits ((clipped_classification new_ c.rays.vertex.1).2.mpr
    ((clipped_classification old c.rays.vertex.1).2.mp c.inside)) l r

private def transfer_gap {a b : Point}
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (new_ : ∀ k ∈ N, k.Local (upperClosure S) (upperClosure T))
    (wit : SlabWitness S T H a b) (delta : Changes T H N a.1 b.1) :
    SlabWitness S T N a b := by
  have l := fun {p : Point} (h : p.1 ≤ a.1) => delta.front (fun k => k.1.not_ge h)
  have r := fun {p : Point} (h : b.1 ≤ p.1) => delta.front (fun k => k.2.not_ge h)
  cases wit with
  | point c => exact .point (transfer_point old new_ c (l le_rfl c.leftExit) (r le_rfl c.rightExit))
  | tangent c d g =>
    exact .tangent (transfer_point old new_ c
        (l (c.origin_mem.1.trans c.origin_mem.2) c.leftExit) (l le_rfl c.rightExit))
      (transfer_point old new_ d (r le_rfl d.leftExit)
        (r (d.origin_mem.1.trans d.origin_mem.2) d.rightExit))

      ⟨g.c,g.d,g.edge,g.leftClear,g.rightClear,g.leftTime,g.rightTime,
        g.leftBounds,g.rightBounds,g.leftHit,g.rightHit⟩
  | boundaryRight g =>
    exact .boundaryRight ⟨g.selectedMarker,g.equality,g.c,g.d,g.innerEdge,g.equalityOnEdge,
      r le_rfl g.equalityOnOuter,l le_rfl g.selectedOnOuter,g.selectedClear⟩
  | boundaryLeft g =>
    exact .boundaryLeft ⟨g.selectedMarker,g.equality,g.c,g.d,g.innerEdge,g.equalityOnEdge,
      l le_rfl g.equalityOnOuter,r le_rfl g.selectedOnOuter,g.selectedClear⟩
  | trivial c d e p q hp hq f g =>
    exact .trivial c d e _ _ hp hq (l le_rfl f) (r le_rfl g)
  | pastRight p q f g i j => exact .pastRight _ _ (l le_rfl f) (r le_rfl g) i j
  | pastLeft p q f g i j => exact .pastLeft _ _ (l le_rfl f) (r le_rfl g) i j

theorem shrink_gap (m : MarkerGap S T H)
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (shrunk : N = protectedCuts m) :
    ∃ e : MarkerGap S T N, e.lo = m.lo ∧ e.hi = m.hi ∧
      protectedCuts e = N ∧ e.eligible (protectedCuts e) = m.eligible (protectedCuts m) := by
  have orig {k : Shortcut} (mk : k ∈ N) := Finset.mem_filter.mp (shrunk ▸ mk :
    k ∈ protectedCuts m)
  have new_ := fun k (mk : k ∈ N) => old k (orig mk).1
  have delta : Changes T H N m.lo.1 m.hi.1 :=
    ⟨fun k before gone => by
      by_contra off
      exact gone (shrunk.symm ▸ (Finset.mem_filter.mpr ⟨before,off⟩ : k ∈ protectedCuts m)),

      fun _ mk no => (no (orig mk).1).elim⟩
  let e : MarkerGap S T N := ⟨_,_,transfer_gap old new_ m.witness delta⟩
  have eq : protectedCuts e = N := by
    ext k
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,(orig h).2⟩⟩
  refine ⟨e,rfl,rfl,eq,?_⟩
  rw [eq]
  exact congrArg (eligible m) shrunk

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
