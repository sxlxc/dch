module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

def contentKeys (d : SiteData) :=
  [d.lo.addr,d.hi.addr] ++ (d.lo.line.map Line.addr).toList ++
    (d.hi.line.map Line.addr).toList ++ d.storage.keys.toList

def controlKeys (d : SiteData) := d.addr :: (d.owner.map OwnerRec.addr).toList

theorem split_keys (d : SiteData) :
    d.ids.Perm (controlKeys d ++ contentKeys d) := by
  have perm := (List.perm_append_comm
    (l₁:=[d.lo.addr,d.hi.addr] ++ (d.lo.line.map Line.addr).toList ++
      (d.hi.line.map Line.addr).toList) (l₂:=(d.owner.map OwnerRec.addr).toList)).append_right
        d.storage.keys.toList
  simpa only [SiteData.ids,controlKeys,contentKeys,List.cons_append,List.append_assoc] using
    perm.cons d.addr

theorem split_all (zs : List SiteData) :
    (zs.flatMap SiteData.ids).Perm (zs.flatMap controlKeys ++ zs.flatMap contentKeys) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    simp only [List.flatMap_cons]
    refine ((split_keys z).append ih).trans ?_
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=contentKeys z) (l₂:=zs.flatMap controlKeys)).append_right
      (zs.flatMap contentKeys) |>.append_left (controlKeys z))

def Contents (x : Data) (old now : Heap) :=
  ∀ i ∈ x.both.flatMap contentKeys, now.lookup i = old.lookup i

theorem content_off {i : ℕ} (graph : Graph x r h) (m : i ∈ x.both.flatMap contentKeys) :
    i ∈ x.both.flatMap SiteData.ids ∧ i ∉ x.both.flatMap controlKeys ∧ i ∉ both (archives x) := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  have sep := (List.nodup_append.mp ((split_all _).nodup_iff.mp nd)).2.2
  have off : i ∉ x.both.flatMap controlKeys := fun hit => sep _ hit _ m rfl
  refine ⟨(split_all _).mem_iff.mpr (List.mem_append_right _ m),off,?_⟩
  rw [both_eq]
  intro hit
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp hit
  exact off (List.mem_flatMap.mpr ⟨d,md,by simp [controlKeys]⟩)

theorem marked_contents
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (clip : Clipped r x b gone t z core g) :
    ∃ old, Graph x r old ∧ Contents x old g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨old,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨_,part,keep⟩ := marked_outside link prep.near
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  refine ⟨old,live.graph,?_⟩
  intro i m
  obtain ⟨pos,off,sites⟩ := content_off live.graph m
  have key : i ∈ old := by
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ pos)
  have fresh : i ∉ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
    intro hit
    obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨d,md,eq⟩ := List.mem_filterMap.mp (owners_mem mo)
    exact off (List.mem_flatMap.mpr ⟨d,md,by simp [controlKeys,eq]⟩)
  have root : i ≠ r := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ pos))
  have away : OutsideLane x i := fun hit =>
    (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
      (List.mem_append_left _ hit) _ pos rfl
  have tag := tag_site live log pos
  have diff : i ≠ (tab a.pivot).addr := by
    intro e;rw [e,tag_incident live log mp] at tag;contradiction
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  have before := log.untouched live key fresh (fun d md _ _ _ e =>
    sites (by rw [both_eq,e];exact List.mem_map_of_mem md))
  have lk := (det.same _ root sites).trans ((idx.other _ tag).trans
    (before.trans (Placement.internal live.graph live.placed (.inr pos) rd)))
  have last := (keep _ (Finmap.mem_of_lookup_eq_some lk) away (.inr diff)).trans lk
  exact (clip.site live.graph pos).trans ((unframe sp (part.read last)
    (part.sep _ (Finmap.mem_of_lookup_eq_some last))).trans rd.symm)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
