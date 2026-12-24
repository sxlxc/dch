module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open CutList WindowQueue

theorem Slab.stream_sub (a : Slab τ scan) (d : Bool) :
    (stream d a.rows).Sublist (scan.x.serial (if d then b else !b)) := by
  obtain ⟨pre,post,eq⟩ := a.source d
  refine List.Sublist.trans ?_ (show (History.plain scan.x _).Sublist _ from List.filter_sublist)
  rw [eq]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem collect (rs : List (Bool × SiteData)) :
    (rs.map Prod.snd).Perm (stream false rs ++ stream true rs) := by
  induction rs with
  | nil => exact .nil
  | cons y rs ih =>
    rcases y with ⟨_|_,z⟩
    · exact ih.cons z
    exact (ih.cons z).trans List.perm_middle.symm

theorem Slab.unique (a : Slab τ scan) : (a.sites.flatMap SiteData.ids).Nodup := by
  obtain ⟨_,g,_⟩ := a.closed
  have nd := (List.nodup_append.mp (List.nodup_cons.mp g.unique).2).2.1
  have sub := (a.stream_sub false).append (a.stream_sub true)
  apply ((collect a.rows).flatMap_right SiteData.ids).nodup_iff.mpr
  apply (sub.flatMap SiteData.ids).nodup
  have simple := (((scan.x.serial_perm false).append (scan.x.serial_perm true)).flatMap_right
    SiteData.ids).nodup_iff.mpr nd
  cases b
  · exact ((List.perm_append_comm (l₁:=scan.x.serial false) (l₂:=scan.x.serial true)).flatMap_right
      SiteData.ids).nodup_iff.mp simple
  exact simple

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

theorem Slab.reverse_live (a : Slab τ (ofScan scan)) {z : SiteData} (m : z ∈ stream true a.rows) :
    z.polarity = b ∧ z.owner = none ∧ z.lo.kind = .equality ∧ z.hi.kind = .equality ∧
    z.inner = [] ∧ z.handle = .nil ∧ z.storage = ∅ ∧ z.splitterPhi = 0 ∧
    scan.t.heap.lookup z.lo.addr = some (boundRow z.lo) ∧
    scan.t.heap.lookup z.hi.addr = some (boundRow z.hi) ∧
    ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → scan.t.heap.lookup l.addr = some (lineRow l) := by
  obtain ⟨_,_,_,_,sp,_,_,_,ext,_⟩ := scan.scan.frame.frame
  have live := ext b z (a.exterior _ m)
  obtain ⟨_,plain,pol⟩ := a.archive m
  obtain ⟨lo,hi,nil,_⟩ := reverse_descriptor a.aligned _ m
  obtain ⟨c,tree⟩ := live.tree
  have empty : z.entries = [] := by simp [SiteData.entries,nil]
  have ⟨root,_,phi,store⟩ := (show SplitterFast.closed _ _ _ _ _ from tree).resolve_right
    (fun h => h.1 empty)
  refine ⟨pol,plain,lo,hi,nil,root,store,phi,sp.read live.lo.2.1,sp.read live.hi.2.1,?_⟩
  intro l hit
  rcases hit with m|m
  · exact sp.read (live.lo.2.2 l m).2.2.1
  exact sp.read (live.hi.2.2 l m).2.2.1

variable {scan : StageSource r I J K G b flip p xs f}

theorem Slab.ready (a : Slab τ scan) {h : Heap} (g : Graph scan.x r h) :
    ∀ z ∈ a.sites, Ready h z := by
  intro z m
  obtain ⟨⟨d,y⟩,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,_,_⟩ := a.archive (d:=d) (z:=y) (List.mem_map.mpr
    ⟨(d,y),List.mem_filter.mpr ⟨hit,by simp⟩,rfl⟩)
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨lk,lo,hi,_⟩ := (g.resident _).rows i lt
  refine ⟨⟨_,_,lk⟩,?_⟩
  intro v mv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mv
  rcases mv with rfl|rfl
  · exact lo.2.1
  exact hi.2.1

end DCH.Unified.Merger.TwoPhaseEngine
