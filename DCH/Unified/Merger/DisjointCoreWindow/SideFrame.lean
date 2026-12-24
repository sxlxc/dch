module
public import DCH.Unified.Merger.DisjointCoreWindow.SideActivate
public import DCH.Unified.Merger.DisjointCoreWindow.SurvivingFamily
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open Cursor (keys Published At)
open WindowQueue (Rows)
open CutList Scrubbing

def blank : Bool → Cursor.Ends := fun _ => ⟨.nil,.nil,.nil,.nil⟩

variable {zs : List SiteData} {h g f : Heap} {s t : Store R_win 10} {z : SiteData}
  {r i : ℕ} {row : Row}

theorem blank_iff : Published blank h zs ↔ Rows h zs := by
  induction zs with
  | nil => exact iff_of_true trivial trivial
  | cons z zs ih =>
    constructor
    · rintro ⟨⟨_,_,rd⟩,rest⟩
      exact ⟨⟨_,_,rd.site,rd.lo,rd.hi⟩,ih.mp rest⟩
    rintro ⟨⟨_,_,site,lo,hi⟩,rest⟩
    exact ⟨⟨_,_,site,lo,hi⟩,ih.mpr rest⟩

theorem bounds (rows : Rows h zs) (m : z ∈ zs) :
    h.lookup z.lo.addr = some (boundRow z.lo) ∧ h.lookup z.hi.addr = some (boundRow z.hi) := by
  induction zs with
  | nil => contradiction
  | cons u zs ih =>
    obtain ⟨⟨_,_,_,a,b⟩,rest⟩ := rows
    rcases List.mem_cons.mp m with rfl|hit
    · exact ⟨a,b⟩
    exact ih rest hit

structure Rewired (h g : Heap) (zs : List SiteData) : Prop where
  keys : g.keys = h.keys
  away : ∀ i ∉ zs.map SiteData.addr, g.lookup i = h.lookup i
  oldHeaders : ∀ i ∈ zs.map SiteData.addr, ∃ z p q w,
    h.lookup i = some (siteRow z p q .nil .nil w)
  newRows : ∀ d, Rows g (side zs d)

theorem Partitioned.rewired (out : Partitioned s t h g zs blank) (rows : Rows h zs) :
    Rewired h g zs := by
  have newRows (d) := blank_iff.mp (out.rows d)
  refine ⟨out.keys_eq,?_,fun _ m => rows.read m,newRows⟩
  intro j off
  by_cases m : j ∈ zs.flatMap keys
  · obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp m
    have a := bounds rows mu
    have b := bounds (newRows u.polarity) (mem_side.mpr ⟨u,mu,rfl,rfl⟩)
    simp [keys] at hit
    rcases hit with rfl|rfl|rfl
    · exact (off (List.mem_map_of_mem mu)).elim
    · exact b.1.trans a.1.symm
    exact b.2.trans a.2.symm
  exact out.away j m

theorem Rewired.preserve (log : Rewired h g zs) (part : Split s.heap h f)
    (final : Split t.heap g f) (rd : s.heap.lookup i = some row)
    (diff : row 7 ≠ .nil ∨ ∀ a, row 6 ≠ .scalar a) : t.heap.lookup i = some row := by
  by_cases live : i ∈ h
  · obtain ⟨q,lk⟩ := Finmap.mem_iff.mp live
    obtain rfl := Option.some.inj (rd.symm.trans (part.read lk))
    apply final.read
    refine (log.away i ?_).trans lk
    intro hit
    obtain ⟨u,p,w,n,old⟩ := log.oldHeaders _ hit
    cases Option.some.inj (lk.symm.trans old)
    exact diff.elim (fun ne => ne rfl) (fun ne => ne _ rfl)
  have off : i ∉ g := by rwa [← Finmap.mem_keys,log.keys,Finmap.mem_keys]
  rw [final.eq,Finmap.lookup_union_right off]
  rwa [part.eq,Finmap.lookup_union_right live] at rd

theorem Rewired.lanes {J : Inputs} {G : Finset Point} (log : Rewired h g zs)
    (part : Split s.heap h f) (final : Split t.heap g f) (old : TaggedLanes s.heap J G) :
    TaggedLanes t.heap J G := by
  intro d
  obtain ⟨vs,j,pts,path,live⟩ := old d
  refine ⟨vs,j,pts,⟨path.toLayout,fun i lt => log.preserve part final
    (path.nodeRow i lt) (.inl (by simp [TaggedBridgeSearch.taggedRow]))⟩,?_⟩
  intro v m
  obtain ⟨⟨c,cache,ptr⟩,record,⟨w,loc,inc,cut⟩,lk⟩ := live _ m
  refine ⟨⟨c,log.preserve part final cache (.inr (by simp [ptr])),ptr⟩,record,
    ⟨w,log.preserve part final loc (.inr (by simp [inc])),inc,cut⟩,log.preserve part final lk (.inr ?_)⟩
  intro a
  change optPtr (record.hitSites 0) ≠ .scalar a
  cases record.hitSites 0 <;> simp [optPtr]

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
