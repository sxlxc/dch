module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Collect

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open DisjointCoreFront
open scoped Classical

theorem Inventory.frameRead {s : WireStore} {d c f : Heap} {ps : List Item}
    (a : Inventory s d c f ps) {i : ℕ} {r : Row} (rd : f.lookup i = some r) :
    s.heap.lookup i = some r :=
  lookup_frame a.split (TieBookWrapper.rightRead a.disjoint rd)

theorem Inventory.wiring {s : WireStore} {d c h f : Heap} {ps : List Item} {xs : List Event} {x : Data}
    {js : List Job} {tab : IncidentTable}
    (a : Inventory s d c (eventHeap xs ∪ f) ps) (job : ItemJobs x ps js)
    (rows : ItemsFor (eventHeap xs ∪ f) h ps xs)
    (keys : d.keys = (dividers xs).toFinset)
    (off : (eventHeap xs).Disjoint f)
    (nodesLive : ∀ b i, i ∈ nodes x b → i ∈ f)
    (indexed : ∀ v ∈ x.all, RoutedLoc f v (tab v))
    (loc : ∀ v ∈ x.all, Away x v.addr ∧ OutsideTable x tab v.addr)
    (idx : ∀ v ∈ x.all, Away x (tab v).addr) :
    Wiring x s.heap xs js := by
  have siteSub : ∀ i ∈ sites js, i ∈ c := by
    rw [job.sites]
    intro i m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact Finmap.mem_keys.mp (a.allocated.symm ▸ List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_,mp,header_mem p⟩))
  have siteNd : (sites js).Nodup := by
    rw [job.sites]
    apply List.Nodup.sublist _ a.unique
    clear a job rows siteSub
    induction ps with
    | nil => exact .slnil
    | cons p ps ih =>
      exact List.Sublist.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ ih))))
  have divSub : ∀ i ∈ dividers xs, i ∈ d :=
    fun _ m => Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  have evSub : ∀ i ∈ xs.map Event.slot, i ∈ eventHeap xs :=
    fun _ m => Finmap.mem_keys.mp ((eventHeap_keys xs).symm ▸ List.mem_toFinset.mpr m)
  have free (i : ℕ) (m : i ∈ xs.map Event.slot ++ dividers xs) : i ∉ f :=
    (List.mem_append.mp m).elim (fun n => off _ (evSub _ n))
      (fun n live => a.disjoint _ (divSub _ n) (Finmap.mem_union.mpr (.inr live)))
  have boxEq : js.map Job.box = dividers xs := job.boxes.trans ((boxIds_eq ps).trans (congrArg dividers rows.1))
  have away (i : ℕ) (m : i ∉ f) : Away x i := fun b n => m (nodesLive b i n)
  have boxOff (i : ℕ) (m : i ∈ d) : i ∉ f :=
    fun n => a.disjoint _ m (Finmap.mem_union.mpr (.inr n))
  have siteOff (i : ℕ) (m : i ∈ c) : i ∉ f :=
    fun n => a.split.sep _ m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr n))))
  have tableRows (v) (m : v ∈ x.all) := indexed v m
  have locLive (v) (m : v ∈ x.all) : v.addr ∈ f :=
    Finmap.mem_of_lookup_eq_some (Classical.choose_spec (tableRows v m).1).1
  have idxLive (v) (m : v ∈ x.all) : (tab v).addr ∈ f :=
    Finmap.mem_of_lookup_eq_some (tableRows v m).2
  have read {i r} (lk : f.lookup i = some r) : s.heap.lookup i = some r :=
    a.frameRead (TieBookWrapper.rightRead off lk)
  refine ⟨siteNd,?_,?_,fun i m => away i (free i m),?_,⟨tab,⟨?_,loc,idx,?_⟩,?_⟩⟩
  · rw [boxEq]
    intro i m n
    exact a.split.sep _ (siteSub _ n) (Finmap.mem_union.mpr (.inl (divSub _ m)))
  · intro i m n
    exact a.split.sep _ (siteSub _ m) ((List.mem_append.mp n).elim
      (fun e => Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (evSub _ e)))))
      (fun d => Finmap.mem_union.mpr (.inl (divSub _ d))))
  · rw [← rows.1]
    exact inventory_assignments a job (fun p m => (rows.2 p m).1) (fun i m => away i (boxOff i m))
      (fun i m => away i (siteOff i m))
  · intro v m
    obtain ⟨⟨r,lk,p,q⟩,rd⟩ := tableRows v m
    exact ⟨⟨r,read lk,p,q⟩,read rd⟩
  · intro z m
    have box := boxOff _ (divSub _ (boxEq ▸ List.mem_map_of_mem m))
    have site := siteOff _ (siteSub _ (List.mem_map_of_mem (f:=fun j : Job => j.site.addr) m))
    exact ⟨job.members _ m,fun v n e => box (e ▸ idxLive v n),fun v n e => site (e ▸ idxLive v n),
      fun k => by obtain ⟨v,n,eq⟩ := List.mem_map.mp k; exact site (eq ▸ locLive v n)⟩
  intro v m
  exact ⟨fun n => free _ n (locLive v m),fun n => free _ n (idxLive v m)⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
