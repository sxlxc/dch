module
public import DCH.Unified.Merger.SpineFront.Division
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Extract
variable {x : Data} {base g h out owned ext : Heap} {root i : ℕ} {tab : IncidentTable}
  {zs : List SiteData} {l r : List ℕ}

structure Exterior (x : Data) (root : ℕ) (h ext : Heap) (l xs r : List ℕ) : Prop where
  archivesLive : Chains ext (outside (archives x) xs)
  spineLive : line ext (l ++ r)
  header : ext.lookup root = some (writeHeads (headerRow x) (outside (archives x) xs))
  cuts : CutEndpoints x ext
  cache : ∀ v ∈ x.all, ext.lookup v.cache = h.lookup v.cache
  owner : ∀ z ∈ x.both, ∀ o ∈ z.owner, ext.lookup o.addr = h.lookup o.addr
  incident : ∀ i, i ∉ x.ids root → ext.lookup i = h.lookup i

theorem exterior_live (graph : Graph x root base) (ov : SpineOverlay x g h)
    (eq : addresses x = l ++ (zs.map SiteData.addr ++ r)) (nd : (addresses x).Nodup)
    (perm : x.both.Perm (remainder x zs ++ zs))
    (plain : ∀ z ∈ zs, z ∈ x.both ∧ z.owner = none)
    (log : Unlinked x root h out l (zs.map SiteData.addr) r)
    (div : Division x zs out owned ext) : Exterior x root h ext l (zs.map SiteData.addr) r := by
  have sep := List.nodup_cons.mp graph.unique
  have uniq := List.nodup_append.mp sep.2
  have unique := uniq.2.1
  rw [(perm.flatMap_right _).nodup_iff,List.flatMap_append] at unique
  have rest (z) (m : z ∈ remainder x zs) (i) (n : i ∈ z.ids) : i ∉ zs.flatMap SiteData.ids :=
    fun hit => (List.nodup_append.mp unique).2.2 i (List.mem_flatMap.mpr ⟨z,m,n⟩) i hit rfl
  have sub : zs.flatMap SiteData.ids ⊆ x.both.flatMap SiteData.ids := by
    intro i m
    exact (perm.flatMap_right _).mem_iff.mpr (by rw [List.flatMap_append];exact List.mem_append_right _ m)
  have headers : both (archives x) ⊆ x.both.flatMap SiteData.ids := by
    rw [both_eq]
    intro i m
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨z,n,by simp [SiteData.ids]⟩
  have lift {j : Fin 10} {ys : List ℕ} (w : Walk out j ys)
      (src : ys ⊆ both (archives x)) (off : ∀ i ∈ ys, i ∉ zs.map SiteData.addr) : Walk ext j ys := by
    apply w.move
    intro i m q lk
    have hit := src m
    rw [both_eq] at hit
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,(div.away _ (rest z (List.mem_filter.mpr ⟨mz,decide_eq_true (off _ m)⟩)
      _ (by simp [SiteData.ids]))).trans lk,rfl⟩
  have keep (i) (m : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node ++
      (x.cuts false ++ x.cuts true).flatMap Cut.ids) : ext.lookup i = h.lookup i :=
    (div.away _ (fun n => uniq.2.2 _ m _ (sub n) rfl)).trans
      (log.same _ (fun e => sep.1 (List.mem_append_left _ (e ▸ m)))
        (fun n => uniq.2.2 _ m _ (headers n) rfl))
  refine ⟨⟨fun b => ?_,log.chains.unique⟩,?_,?_,?_,?_,?_,?_⟩
  · have src : outside (archives x) (zs.map SiteData.addr) b ⊆ both (archives x) :=
      fun _ m => member_iff.mpr ⟨b,((Extract.exterior ..).mp m).1⟩
    have off := fun i m => ((Extract.exterior (archives x) (zs.map SiteData.addr) b i).mp m).2
    exact ⟨lift (log.chains.path b).1 src off,lift (log.chains.path b).2
      (fun _ m => src (List.mem_reverse.mp m)) (fun _ m => off _ (List.mem_reverse.mp m))⟩
  · have src : l ++ r ⊆ both (archives x) := by
      have inc : addresses x ⊆ both (archives x) := by rw [both_eq];exact List.map_subset _ (in_archive ov)
      rw [eq] at inc
      intro i m;apply inc;simp only [List.mem_append] at m ⊢;tauto
    rw [eq] at nd
    obtain ⟨_,tail,left⟩ := List.nodup_append.mp nd
    have off : ∀ i ∈ l ++ r, i ∉ zs.map SiteData.addr := by
      intro i m n
      exact (List.mem_append.mp m).elim (fun a => left _ a _ (List.mem_append_left _ n) rfl)
        (fun a => (List.nodup_append.mp tail).2.2 _ n _ a rfl)
    exact ⟨lift log.path.1 src off,lift log.path.2 (fun _ m => src (List.mem_reverse.mp m))
      (fun _ m => off _ (List.mem_reverse.mp m))⟩
  · exact (div.away _ (fun m => sep.1 (List.mem_append_right _ (sub m)))).trans log.rootRow
  · intro d c mc
    obtain ⟨a,b,br,row,lk,ca,cb⟩ := ov.endpoints _ _ mc
    have hit : c ∈ x.cuts false ++ x.cuts true := by cases d <;> simp [mc]
    exact ⟨a,b,br,row,(keep _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c,hit,List.mem_cons_self⟩))).trans lk,ca,cb⟩
  · exact fun v m => keep _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem m))))
  · intro z m o own
    change z.owner = some o at own
    have mz := (List.mem_append.mp (perm.subset m)).resolve_right fun n => by
      rw [(plain z n).2] at own;contradiction
    have pos : o.addr ∈ z.ids := by simp [SiteData.ids,own]
    have key := List.mem_flatMap.mpr (show ∃ y ∈ x.both, o.addr ∈ y.ids from ⟨z,m,pos⟩)
    refine (div.away _ (rest z mz _ pos)).trans (log.same _
      (fun e => sep.1 (List.mem_append_right _ (e ▸ key))) ?_)
    intro hit
    rw [both_eq] at hit
    obtain ⟨w,mw,addr⟩ := List.mem_map.mp hit
    obtain ⟨_,_,lk⟩ := (Scrubbing.site_old graph mw).1
    rw [addr,(owner_access graph m own).2.1] at lk
    have diff := congrFun (Option.some.inj lk) 6
    contradiction
  intro i m
  have no : i ∉ x.both.flatMap SiteData.ids := fun n => m (.tail _ (List.mem_append_right _ n))
  exact (div.away _ (fun n => no (sub n))).trans
    (log.same _ (fun e => m (e ▸ List.mem_cons_self)) fun n => no (headers n))

end DCH.Unified.Merger.SpineFront
