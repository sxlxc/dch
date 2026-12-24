module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRaw
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

abbrev locKeys (x : Data) := x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node

theorem locBody (m : i ∈ locKeys x) : i ∈ x.bodyIds :=
  List.mem_append_left _ (List.mem_append_left _ m)

theorem awayCuts (nd : (x.ids root).Nodup) (m : i ∈ locKeys x) :
    i ∉ (x.cuts d).flatMap Cut.ids := by
  intro bad
  obtain ⟨z,mz,k⟩ := List.mem_flatMap.mp bad
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp nd).2).1).2.2
    _ m _ (List.mem_flatMap.mpr ⟨_,mem_pool mz,k⟩) rfl

theorem addrLoc (mv : v ∈ x.all) : v.addr ∈ locKeys x :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mv))

theorem cacheLoc (mv : v ∈ x.all) : v.cache ∈ locKeys x :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mv))

theorem subAll (sub : us ⊆ x.lane d) : us ⊆ x.all := fun _ m => mem_all (sub m)

theorem AdjacentRun.Processed.newHeader
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (raw : Raw x root tab h) (sub : us ⊆ x.lane d) :
    (repinned job us g).lookup root = some (headerRow dst) := by
  have off : root ∉ us.map Loc.cache := fun n =>
    raw.head_free (locBody (List.mem_append_left _ (List.mem_append_right _
      (List.map_subset _ (subAll sub) n))))
  have clear : root ∉ (x.cuts d).flatMap Cut.ids := by
    intro m
    obtain ⟨z,mz,m⟩ := List.mem_flatMap.mp m
    exact raw.head_free (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,mem_pool mz,m⟩)))
  obtain ⟨w,read,lo⟩ := p.state.heads false
  obtain ⟨_,rd,hi⟩ := p.state.heads true
  cases Option.some.inj (rd.symm.trans read)
  rw [repinned,putPins_off (fun m => off (List.map_subset _ anchors_subset m)),read]
  apply congrArg some
  funext j
  by_cases six : j = 6
  · subst j; exact lo
  by_cases seven : j = 7
  · subst j; exact hi
  rw [a.header six seven]
  exact (p.unmodified ⟨clear,fun _ => ⟨six,seven⟩,fun _ => seven⟩).lookup
    ((rinse_keep off).trans raw.header) read

theorem Relabeled.cached_eq (a : Relabeled x dst) (v : Loc) :
    cached (Relabel.loc a.tags v) = cached v := by
  unfold cached
  rw [show (Relabel.loc a.tags v).incident = v.incident from congrFun a.incident v]
  rfl

theorem AdjacentRun.Processed.newRaw
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (graph : Graph x root base) (raw : Raw x root tab h) (sub : us ⊆ x.lane d) :
    Raw dst root (a.table tab) (repinned job us g) := by
  have inv := p.live_ids (job:=job) a graph raw
  refine ⟨inv.simple,inv.keys,p.newHeader a raw sub,?_,?_,?_⟩ <;>
    rw [a.all] <;> intro w mw <;> obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
  · rw [a.read graph mv]
    have off := raw.table_off mv
    apply column_eq (raw.records v mv)
    intro j
    apply p.column
    · refine ⟨?_,fun e => (off (by rw [e];exact List.mem_cons_self)).elim,fun m => ?_⟩
      · intro m
        obtain ⟨c,mc,mi⟩ := List.mem_flatMap.mp m
        exact off (Chord.cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mc,mi⟩))
      exact (off (.tail _ (locBody (List.mem_append_left _ (List.mem_append_left _
        (List.map_subset _ (subAll sub) m)))))).elim
    intro m
    exact (off (.tail _ (locBody (List.mem_append_left _ (List.mem_append_right _
      (List.map_subset _ (subAll sub) m)))))).elim
  · rw [a.read graph mv]
    obtain ⟨r,rd,ptr⟩ := raw.pointer v mv
    have nr : v.addr ≠ root := fun e => raw.head_free (e ▸ locBody (addrLoc mv))
    obtain ⟨_,lk,same⟩ := p.column (job:=job) (i:=v.addr) (j:=6)
      ⟨awayCuts raw.unique (addrLoc mv),fun e => (nr e).elim,fun _ => by decide⟩
      (fun _ => by decide) _ rd
    exact ⟨_,lk,same.trans ptr⟩
  obtain ⟨r,rd,eq⟩ := raw.cache v mv
  have nr : v.cache ≠ root := fun e => raw.head_free (e ▸ locBody (cacheLoc mv))
  have off : v.cache ∉ us.map Loc.addr := fun m =>
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp raw.unique_body).1).1).1).2.2 _
      (List.map_subset _ (subAll sub) m) _ (List.mem_map_of_mem mv) rfl
  have read (j : Fin 10) (ne : j ≠ 8) : Unmodified h (repinned job us g) v.cache j :=
    p.column ⟨awayCuts raw.unique (cacheLoc mv),fun e => (nr e).elim,fun m => (off m).elim⟩
      (fun _ => ne)
  obtain ⟨q,lk,_⟩ := read 0 (by decide) _ rd
  refine ⟨_,lk,?_⟩
  rw [Codec.rewind_cache p.state.unique (a.mem_all mv),a.cached_eq,←eq,
    Codec.rewind_cache raw.unique mv]
  funext j
  by_cases e : j = 8
  · simp [e]
  simp [e,(read j e).lookup rd lk]

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
