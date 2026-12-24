module
public import DCH.Unified.Merger.DisjointCoreWindow.QueuedSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open WindowQueue TaggedLane
open DCH.JoinDelete.Physical (Directory)

variable {x : Data} {v t : Store R_win 10} {f g : Heap} {zs : List SiteData} {i : ℕ}
  {r : ℕ} {b flip : Bool} {a : Anchors} {lo hi : Loc}
  {row : Row} {J : Inputs} {G : Finset Point}

theorem WindowQueue.Rows.read (rows : Rows g zs) (m : i ∈ zs.map SiteData.addr) :
    ∃ z p q next, g.lookup i = some (siteRow z p q .nil .nil next) := by
  induction zs with
  | nil => simp at m
  | cons z zs ih =>
    obtain ⟨⟨p,q,lk,_⟩,tail⟩ := rows
    rcases List.mem_cons.mp m with rfl|hit
    · exact ⟨_,_,_,_,lk⟩
    exact ih tail hit

theorem Queued.preserve (q : Queued x r b flip a lo hi v t f zs) (rd : v.heap.lookup i = some row)
    (diff : row 7 ≠ .nil ∨ ∀ a, row 6 ≠ .scalar a) : t.heap.lookup i = some row := by
  obtain ⟨h,g,s,sp,part,_,log,rows,_⟩ := q.frame
  by_cases m : i ∈ h
  · obtain ⟨old,lk⟩ := Finmap.mem_iff.mp m
    obtain rfl := Option.some.inj (rd.symm.trans (sp.read lk))
    apply part.read
    refine (log.away _ ?_).trans lk
    intro hit
    obtain ⟨n,after⟩ := log.rows _ hit _ lk
    obtain ⟨z,p,u,w,read⟩ := rows.read hit
    have eq := Option.some.inj (after.symm.trans read)
    rcases diff with ne|ne
    · exact ne (congrFun eq 7)
    exact ne _ (congrFun eq 6)
  have off : i ∉ g := by rwa [← Finmap.mem_keys,log.keys,Finmap.mem_keys]
  rw [part.eq,Finmap.lookup_union_right off]
  rwa [sp.eq,Finmap.lookup_union_right m] at rd

theorem Queued.lanes (q : Queued x r b flip a lo hi v t f zs) (lanes : TaggedLanes v.heap J G) :
    TaggedLanes t.heap J G := by
  intro d
  obtain ⟨vs,j,pts,layout,live⟩ := lanes d
  refine ⟨vs,j,pts,⟨layout.toLayout,fun i hi => q.preserve (layout.nodeRow i hi) (.inl ?_)⟩,?_⟩
  · simp [TaggedBridgeSearch.taggedRow]
  intro u m
  obtain ⟨⟨c,cache,ptr⟩,record,⟨r,loc,inc,cut⟩,lk⟩ := live _ m
  refine ⟨⟨c,q.preserve cache (.inr (by simp [ptr])),ptr⟩,record,
    ⟨r,q.preserve loc (.inr (by simp [inc])),inc,cut⟩,q.preserve lk (.inr ?_)⟩
  intro a
  change optPtr (record.hitSites 0) ≠ .scalar a
  cases record.hitSites 0 <;> simp [optPtr]

theorem Queued.keys (q : Queued x r b flip a lo hi v t f zs) : t.heap.keys = v.heap.keys := by
  obtain ⟨_,_,_,sp,part,_,log,_⟩ := q.frame
  simp only [part.eq,sp.eq,Finmap.keys_union,log.keys]

theorem Queued.names {I : Inputs} {K : Finset Point} {u u' : Name} {b flip : Bool}
    {p : Point} {xs : List Point} {a : Anchors} {lo hi : Loc}
    (q : Queued x r b flip a lo hi v t f zs) (old : LaneNames I J K b flip p xs u u' x a lo hi v.heap) :
    LaneNames I J K b flip p xs u u' x a lo hi t.heap := by
  have mem (i) (m : i ∈ v.heap) : i ∈ t.heap := by rw [← Finmap.mem_keys,q.keys,Finmap.mem_keys];exact m
  obtain ⟨pre,post,vs,span,pts,live,src,names,lower⟩ := old.edit
  exact ⟨fun w mw ne => (old.survivor w mw ne).imp_right (mem _),old.lowered,old.other,
    pre,post,vs,span,pts,fun _ m => mem _ (live _ m),src,names,lower⟩

end DCH.Unified.Merger.DisjointCoreWindow
