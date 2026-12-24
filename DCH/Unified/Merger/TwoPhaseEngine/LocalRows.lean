module
public import DCH.Unified.Merger.TwoPhaseEngine.Unlink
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

open CutList RetireQueue DCH.Unified.JoinDelete
variable {g h : Heap} {x : Data} {z : SiteData}

theorem closed_transfer (cl : ClosedSite x g z)
    (fixed : ∀ i ∈ contentKeys z, h.lookup i = g.lookup i) : ClosedSite x h z := by
  have bound (a : BoundRec) (m : a ∈ [z.lo,z.hi]) (rd : a.stored x g) : a.stored x h := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    refine ⟨rd.1,(fixed _ ?_).trans rd.2.1,?_⟩
    · rcases m with rfl|rfl <;> simp [contentKeys]
    intro l hit
    obtain ⟨u,w,lk,rest⟩ := rd.2.2 l hit
    refine ⟨u,w,(fixed _ ?_).trans lk,rest⟩
    change a.line = some l at hit
    rcases m with rfl|rfl <;> simp [contentKeys,hit]
  refine ⟨cl.closed,cl.length,cl.tree,?_,bound _ (by simp) cl.lo,bound _ (by simp) cl.hi⟩
  intro i row lk
  exact (fixed i (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))))).trans (cl.stored i row lk)

theorem content_live (cl : ClosedSite x g z) {i : ℕ} (m : i ∈ contentKeys z) : i ∈ g := by
  simp only [contentKeys,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Option.mem_toList,Finset.mem_toList,Finmap.mem_keys] at m
  rcases m with (((rfl|rfl)|l)|l)|st
  · exact Finmap.mem_of_lookup_eq_some cl.lo.2.1
  · exact Finmap.mem_of_lookup_eq_some cl.hi.2.1
  · obtain ⟨line,m,rfl⟩ := Option.map_eq_some_iff.mp l
    exact Finmap.mem_of_lookup_eq_some (cl.lo.2.2 _ m).2.2.1
  · obtain ⟨line,m,rfl⟩ := Option.map_eq_some_iff.mp l
    exact Finmap.mem_of_lookup_eq_some (cl.hi.2.2 _ m).2.2.1
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp st
  exact Finmap.mem_of_lookup_eq_some (cl.stored _ _ lk)

/-- Normalize only the headers at the input interface. Both sets of
external links and the old work link start null. -/
def clearHeaders (h : Heap) : List SiteData → Heap
  | [] => h
  | z::zs => (clearHeaders h zs).insert z.addr (siteRow z .nil .nil)

theorem clearHeaders_spec {zs : List SiteData} (nd : (zs.map SiteData.addr).Nodup)
    (live : ∀ z ∈ zs, z.addr ∈ h) :
    let k := clearHeaders h zs
    k.keys = h.keys ∧ (∀ i ∉ zs.map SiteData.addr, k.lookup i = h.lookup i) ∧
      ∀ z ∈ zs, k.lookup z.addr = some (siteRow z .nil .nil) := by
  induction zs with
  | nil => exact ⟨rfl,fun _ _ => rfl,by simp⟩
  | cons z zs ih =>
    obtain ⟨off,more⟩ := List.nodup_cons.mp nd
    obtain ⟨keys,away,hdr⟩ := ih more (fun _ m => live _ (.tail _ m))
    refine ⟨?_,?_,?_⟩
    · rw [clearHeaders,keys_insert_eq,keys,Finset.insert_eq_of_mem
        (Finmap.mem_keys.mpr (live z List.mem_cons_self))]
    · intro i m
      simp only [List.map_cons,List.mem_cons,not_or] at m
      rw [clearHeaders,Finmap.lookup_insert_of_ne _ m.1,away _ m.2]
    intro y m
    rw [clearHeaders]
    rcases List.mem_cons.mp m with rfl|n
    · exact Finmap.lookup_insert _
    have lk := hdr _ n
    exact (Finmap.lookup_insert_of_ne _ (show y.addr ≠ z.addr from
      fun e => off (e ▸ List.mem_map_of_mem n))).trans lk

theorem Slab.move_site (a : Slab τ scan) (m : z ∈ scan.x.both)
    (cl : ClosedSite scan.x g z)
    (same : ∀ i ∉ scan.x.both.map SiteData.addr, h.lookup i = g.lookup i) :
    ClosedSite scan.x h z := by
  obtain ⟨_,graph,_⟩ := a.closed
  apply closed_transfer cl
  intro i n
  apply same
  rw [← ArchivePath.both_eq]
  exact (content_off graph (List.mem_flatMap.mpr ⟨z,m,n⟩)).2.2

end DCH.Unified.Merger.TwoPhaseEngine
