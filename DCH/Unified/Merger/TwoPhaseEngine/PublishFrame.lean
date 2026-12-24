module
public import DCH.Unified.Merger.TwoPhaseEngine.LinkedSite
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DividerDomain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open CutList DCH.Unified.JoinDelete
open GuardWindowBridge Schedule DisjointCoreBack
open DisjointCoreTwoPhase.Engine
variable {g h frame : Heap} {sta edit : List SiteData} {z : SiteData}

variable {s : State} {dead divHeap phy tape : Heap} {raw : List Event} {pool : Finset Point}
  {es : Entries} {I J : Inputs} {K G : Finset Point} {xs : List Point}
  {p : Point} {b flip : Bool} {retired : List SiteData}

/-- The caller owns the directory and the search paths. The retired
descriptors and raw stream are separate from the two new archives. -/
structure Debris (s : State) (dead divHeap frame phy tape : Heap) (retired : List SiteData)
    (pool : Finset Point) (es : Entries) (raw : List Event) (I J : Inputs)
    (K G : Finset Point) : Prop where
  partition : Split (divHeap ∪ frame) divHeap frame
  dividerKeys : divHeap.keys = (dividers raw).toFinset
  sep : dead.Disjoint (Emit.eventHeap raw ∪ (divHeap ∪ frame))
  events : (Emit.eventHeap raw).Disjoint (divHeap ∪ frame)
  sites : Cleanup.RetiredSites dead (saved s (cell 29)) retired
  head : saved s (Emit.source 3) = headE raw
  stream : LocalSearch.Stream (Emit.eventHeap raw) phy pool es raw
  unique : (raw.map Event.slot).Nodup
  geometry : ∀ᶠ τ in levels, Emit.Occurrences raw τ (painted τ I K) (painted τ J G)
  directory : DirectoryAt s (divHeap ∪ frame) phy tape es raw

theorem Debris.pending {t : State} (data : Debris s dead divHeap frame phy tape retired pool es raw I J K G)
    (bank : saved t = saved s) (sp : Split t.heap h (dead ∪ (Emit.eventHeap raw ∪ (divHeap ∪ frame)))) :
    let rest := Emit.eventHeap raw ∪ (h ∪ (divHeap ∪ frame))
    Cleanup.Pending t rest phy dead.keys.card pool es raw I J K G ∧
    DirectoryAt t rest phy tape es raw ∧ Split rest (Emit.eventHeap raw) (h ∪ (divHeap ∪ frame)) ∧
    dead.keys.card ≤ 5*retired.length := by
  intro rest
  obtain ⟨swap,sep⟩ := sp.swap data.sep
  obtain ⟨part,off⟩ := (show Split (h ∪ (Emit.eventHeap raw ∪ (divHeap ∪ frame))) h
    (Emit.eventHeap raw ∪ (divHeap ∪ frame)) from ⟨rfl,sep⟩).swap data.events
  have deadPart : Split t.heap dead rest := by unfold rest; rw [←part.eq]; exact swap
  have slots : Split rest (Emit.eventHeap raw) (h ∪ (divHeap ∪ frame)) := ⟨rfl,part.sep⟩
  have frameSub : CertRefine.Seed.Contains (divHeap ∪ frame) rest := by
    intro i row lk
    exact (swapSplit slots).read (Finmap.lookup_union_right
      (fun hit => off i hit (Finmap.mem_of_lookup_eq_some lk)) |>.trans lk)
  have stream : LocalSearch.Stream rest phy pool es raw := by
    apply data.stream.move
    intro i m
    have mem : i ∈ Emit.eventHeap raw := by rwa [← Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mem
    exact (slots.read lk).trans lk.symm
  have dir := data.directory
  refine ⟨⟨⟨dead,deadPart,by rw [bank];exact data.sites.owns,rfl⟩,
    by rw [bank];exact data.head,stream,data.unique,data.geometry⟩,
    ⟨by rw [bank];exact dir.records,fun i r lk => frameSub i r (dir.backing i r lk),
      dir.outside,fun i r lk => frameSub i r (dir.paths i r lk),dir.apart⟩,slots,data.sites.size.2⟩

theorem archive_split {full : Heap} (sp : Split full (Emit.eventHeap raw) (h ∪ frame))
    (off : h.Disjoint frame) (keys : h.keys = ((sta ++ edit).flatMap SiteData.ids).toFinset) :
    let out := Emit.eventHeap raw ∪ h
    Split full out frame ∧
      out.keys = (sta.flatMap SiteData.ids ++ edit.flatMap SiteData.ids ++
        raw.map Event.slot).toFinset := by
  intro out
  unfold out
  refine ⟨⟨sp.eq.trans Finmap.union_assoc.symm,
    rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sp.sep).2,off⟩⟩,?_⟩
  ext i
  simp only [Finmap.keys_union,Emit.event_keys,keys,List.flatMap_append,
    List.toFinset_append,Finset.mem_union]
  tauto

end DCH.Unified.Merger.TwoPhaseEngine
