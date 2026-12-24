module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecWire
import Mathlib.Tactic

/-! The original heap already has the physical splice cells, including all four disposable rows and both persistent neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

structure Guards (a : Anchors) (idx : IncidentRec) (h : Heap) (lo hi : Loc) : Prop where
  cells : PivotCells a idx h
  left : (pins lo).live (stripped a idx h)
  right : (pins hi).live (stripped a idx h)
  fields : ∀ v ∈ [lo,hi],
    ∃ row, (stripped a idx h).lookup v.addr = some row ∧ row 5 = .ptr v.node

theorem Guards.pack {M : ℕ → Prop} (v : Guards a idx h lo hi)
    (mask : Packed M h g) : Guards a idx g lo hi := by
  have m := strip mask a idx
  refine ⟨compress_cells mask v.cells,⟨m.mem.mpr v.left.1,m.mem.mpr v.left.2⟩,
    ⟨m.mem.mpr v.right.1,m.mem.mpr v.right.2⟩,?_⟩
  intro z hit
  obtain ⟨_,rd,key⟩ := v.fields z hit
  exact ⟨_,m.read rd,(compress_other (by decide)).trans key⟩

theorem Inside.guards (w : Inside root I J K G u b flip p pkt h g x a lo hi)
    (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer h) :
    Guards a (tab a.pivot) h lo hi := by
  obtain ⟨_,_,ext,_,_,_,post⟩ := w.slab
  have dr : DroppedCut root x b ∅ ext ext := .inl ⟨rfl,rfl⟩
  have keep {i} (m : i ∈ laneIds x) := post.lane_read live.view dr m
  have mp : a.pivot ∈ x.all := inAll (anchor_lane post.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have member {i} (m : i ∈ laneIds x) : i ∈ h := by
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
    exact live.placed.old (lane_base live.view m)
  have cut : PivotCells a (tab a.pivot) h := by
    have hit := post.pivot_cells live.view ov dr
    obtain ⟨_,rd,rest⟩ := hit.loc
    obtain ⟨_,lk,_⟩ := ov.read (live.placed.rows _ (List.mem_toFinset.mpr mp))
    exact ⟨⟨_,(keep (TaggedLane.loc_key mp)).symm.trans rd,rest⟩,member (cache_key mp),
      member (node_key mp),Finmap.mem_of_lookup_eq_some lk,hit.distinct,hit.apart⟩
  have same {i} (m : i ∈ laneIds x) :
      (stripped a (tab a.pivot) ext).lookup i = (stripped a (tab a.pivot) h).lookup i := by
    unfold stripped Anchors.rest
    by_cases e : i = a.pivot.addr
    · subst i;simp
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_erase_ne e]
    by_cases c : i = a.pivot.cache
    · subst i;simp
    rw [Finmap.lookup_erase_ne c,Finmap.lookup_erase_ne c]
    by_cases z : i = a.pivot.node
    · subst i;simp
    rw [Finmap.lookup_erase_ne z,Finmap.lookup_erase_ne z]
    by_cases p : i = (tab a.pivot).addr
    · subst i;simp
    rw [Finmap.lookup_erase_ne p,Finmap.lookup_erase_ne p,keep m]
  have add {v : Loc} (m : v ∈ [lo,hi]) : v ∈ x.all := by
    apply inAll (b:=b)
    exact anchor_lane post.near (by simp at m ⊢;tauto)
  have pin {v : Loc} (m : v ∈ [lo,hi]) (ok : (pins v).live (stripped a (tab a.pivot) ext)) :
      (pins v).live (stripped a (tab a.pivot) h) := by
    have lift {i} (mi : i ∈ laneIds x) (hit : i ∈ stripped a (tab a.pivot) ext) :
        i ∈ stripped a (tab a.pivot) h := by
      rw [Finmap.mem_iff,←same mi]
      exact Finmap.mem_iff.mp hit
    exact ⟨lift (loc_key (add m)) ok.1,lift (node_key (add m)) ok.2⟩
  obtain ⟨left,right⟩ := post.survivors live.view ov dr
  refine ⟨cut,pin (by simp) left,pin (by simp) right,?_⟩
  intro v m
  rw [←same (loc_key (add m))]
  exact post.node_ptr live.view ov dr m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
