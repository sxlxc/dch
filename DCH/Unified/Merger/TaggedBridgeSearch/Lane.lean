module

public import DCH.Unified.Merger.TaggedBridgeSearch.Build
public import DCH.Unified.Merger.TaggedBridgeSearch.Resolve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open GuardWindowBridge
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr front model)

variable {d : Directory} {J : Inputs} {loc : LocatorTable} {h : Rows 10}

def lanePoints (ps : List Point) (side : Bool) : List TaggedPoint :=
  ps.map fun p => ⟨p,CertRefine.Seed.label side⟩

/-- The index supplies the enumeration. Cached point data are also required
for hidden vertices, for which the index makes no visibility guarantee. -/
theorem Build.Source.ofIndex (idx : Arc.Index d J loc h) (side : Bool)
    (cache : ∀ p ∈ J.side side, ∃ r c, h.lookup (loc.locate p) = some r ∧
      r 2 = .ptr c ∧ TaggedPointRow h c ⟨p,CertRefine.Seed.label side⟩) :
    Build.Source h ((J.side side).map loc.locate) (lanePoints (J.side side) side) := by
  have links := (idx.links side).1
  rw [idx.handles] at links
  generalize J.side side = ps at cache links ⊢
  generalize Word.nil = prev at links
  induction ps generalizing prev with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨r,c,lk,ptr,pt⟩ := cache p List.mem_cons_self
    obtain ⟨_,nxt,tail⟩ := links
    exact ⟨⟨r,c,lk,(DirectLinks.at_read lk 1).symm.trans nxt,ptr,pt⟩,
      ih (fun q m => cache q (.tail _ m)) _ tail⟩

theorem ptrChainTagged_build_index_runs {s : Store 16 10}
    (idx : Arc.Index d J loc s.heap) (side : Bool)
    (cache : ∀ p ∈ J.side side, ∃ r c, s.heap.lookup (loc.locate p) = some r ∧
      r 2 = .ptr c ∧ TaggedPointRow s.heap c ⟨p,CertRefine.Seed.label side⟩)
    (start : s.reg 0 = front ((J.side side).map loc.locate)) :
    let ps := J.side side
    ∃ t g ads, buildRoutine.Runs s t (32*ps.length+10) (s.size+ps.length+1) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧
      ads.length = ps.length ∧ t.reg 10 = front ads ∧
      PtrChainTagged t.heap (atAddr ads) (fun i => .ptr (atAddr (ps.map loc.locate) i))
        ⟨model (lanePoints ps side),fun _ _ => none⟩ ∧
      ∀ (i : ℕ) (hi : i < ps.length) (R : ℕ) (u : Store R 10) (src dst : Fin R),
        u.heap = t.heap → u.reg src = .ptr (atAddr ads i) →
        (resolveContactRoutine src dst).Runs u (u.put dst (.ptr (loc.locate ps[i]))) 1 u.size := by
  intro ps
  obtain ⟨t,g,ads,run,out,sep,keys,_,len,_,head,_,chain⟩ :=
    ptrChainTagged_build_runs (Build.Source.ofIndex idx side cache) start
  simp only [lanePoints,List.length_map] at run len
  refine ⟨t,g,ads,run,out,sep,keys,len,head,chain,?_⟩
  intro i hi R u src dst same ptr
  rw [← same] at chain
  exact (resolveContactRoutine_index idx side chain (i:=i)
    (by simpa [SymChain.length,model,lanePoints] using hi) ptr dst hi
    (by rw [idx.handles])).1

end DCH.Unified.Merger.TaggedBridgeSearch
