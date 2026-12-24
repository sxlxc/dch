module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Mounted
import Mathlib.Tactic

/-! The report walk uses only the lower fields. Read them on the mounted
graph and carry the result back to the heap just before hull sewing. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

variable {d : Directory} {I J : Inputs} {K G : Finset Point} {q : Point}
  {u u' : Name} {p : Plan} {x : Data} {r : ℕ} {g h : Heap} {tab : IncidentTable}
  {side flip : Bool} {L : List Point}

set_option maxRecDepth 4096

theorem unsew (z : Hull.Window) (v : TieBookWrapper.Data) (ps : List Point) (k : Heap) :
    Hull.Low (z.heap v ps k) k := by
  intro i s lk
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [Hull.Window.heap,updField_keys,Hull.domain] at mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  refine ⟨r,rd,?_⟩
  intro j small
  have field : Hull.Field k i j (r j) := ⟨_,rd,rfl⟩
  have last : Hull.Field (z.heap v ps k) i j (r j) :=
    (field.sew (es:=z.edges v ps) (fun _ _ => ⟨.inr (by omega),.inr (by omega)⟩)).keep (.inr (by omega))
  obtain ⟨_,out,eq⟩ := last
  obtain rfl := Option.some.inj (lk.symm.trans out)
  exact eq.symm

theorem placedLow (graph : Graph x r h) (place : Placement h g x.all.toFinset tab) :
    Hull.Low h g := by
  intro i row lk
  by_cases loc : ∃ u ∈ x.all, i = u.addr
  · obtain ⟨u,n,rfl⟩ := loc
    refine ⟨_,place.loc u (List.mem_toFinset.mpr n) _ lk,fun k m => ?_⟩
    exact Function.update_of_ne (show k ≠ 6 by omega) ..
  by_cases cache : ∃ u ∈ x.all, i = u.cache
  · obtain ⟨u,n,rfl⟩ := cache
    obtain rfl := Option.some.inj (lk.symm.trans (graph.baseRows n).1)
    refine ⟨_,place.cache _ (List.mem_toFinset.mpr n),fun k m => ?_⟩
    exact Function.update_of_ne (show k ≠ 7 by omega) ..
  exact ⟨_,(place.keep _ (Finmap.mem_of_lookup_eq_some lk) (fun w n =>
    ⟨fun e => loc ⟨w,List.mem_toFinset.mp n,e⟩,fun e => cache ⟨w,List.mem_toFinset.mp n,e⟩⟩)).trans lk,
    fun _ _ => rfl⟩

namespace Mounted
variable (a : Mounted d I J K G q u u' p x h)
include a

theorem live {i : ℕ} (m : i ∈ x.all.map Loc.addr) : i ∈ h.keys ∧ i ≠ p.hull.root := by
  have body : i ∈ x.bodyIds := DisjointCoreCreate.addresses (x:=x) (List.Subset.refl _) m
  exact ⟨a.graph.cover.symm ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ body),
    fun eq => (List.nodup_cons.mp a.graph.unique).1 (eq ▸ body)⟩

theorem point {i : ℕ} (m : i ∈ x.all.map Loc.addr) : Hull.PointAt p.x h i := by
  refine ⟨(a.live m).1,?_⟩
  intro b hit
  rw [← a.index.retained.nodes] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  have nd := (List.nodup_cons.mp a.graph.unique).2
  simp only [List.nodup_append] at nd
  exact nd.1.1.2.2 _ (List.mem_append_left _ m) _ (List.mem_map_of_mem (inAll mem)) rfl

theorem along {i j : ℕ}
    (step : ∃ b k, ((x.lane b).map Loc.addr)[k]? = some i ∧
      ((x.lane b).map Loc.addr)[k+1]? = some j) :
    Hull.PointAt p.x h i ∧ Hull.Field h i 1 (.ptr j) := by
  obtain ⟨b,k,l,r⟩ := step
  rw [List.getElem?_map,Option.map_eq_some_iff] at l
  obtain ⟨_,lk,rfl⟩ := l
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp lk
  obtain ⟨_,_,_,_,_,_,row⟩ := (a.graph.lanes b).cells k hi
  refine ⟨a.point (List.mem_map_of_mem (inAll (List.getElem_mem hi))),_,row,?_⟩
  change DisjointCore.next _ _ = _
  rw [DisjointCore.next,r]
  rfl

theorem route {l r : ℕ} {js : List Job} {es : List Hull.Edge}
    (path : Hull.Contour p.x x l js r es) (nd : (es.map Prod.fst ++ [r]).Nodup) :
    Hull.Route p.x h l js r es := by
  induction path with
  | stop m => exact ⟨_,[],[],.nil (a.point m),.stop (a.point m),rfl⟩
  | along step _ ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨pt,read⟩ := a.along step
    exact (ih tail).along pt read off
  | cross l r m _ ih =>
    obtain ⟨_,_,_,first_,last,rfl⟩ := ih (List.nodup_cons.mp nd).2
    exact ⟨_,_,_,.cons (.stop (a.point m)) l r first_,last,rfl⟩

theorem payload (edit : PerturbedEdit I K side q L J G flip) :
    Hull.Payload (values d J G u') h (delivered I J q) := by
  obtain ⟨legal,eq⟩ := ordinaryEdit edit
  intro w m
  obtain ⟨v,n,pt,id⟩ := a.index.names _ (TieBookWrapper.delivered_mem legal eq _ m)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨b,virtual,_,_,_,_,row⟩ := (a.graph.lanes _).cells i hi
  have real_ : (x.lane (Tie.leader J G w))[i].base ≠ none := by
    rw [Ne,virtual,Loc.virtual,pt,real];split_ifs <;> simp
  obtain ⟨k,base⟩ := Option.ne_none_iff_exists'.mp real_
  have link := (a.base _ (inAll n) k base).2
  rw [pt] at link
  have first : Hull.Field h _ 0 (optPtr _) := ⟨_,row,rfl⟩
  have bit : Hull.Field h _ 4 (TieBookWrapper.bit _) := ⟨_,row,rfl⟩
  rw [base,link,id] at first
  rw [b,id] at bit
  exact ⟨first,bit⟩

theorem ready (edit : PerturbedEdit I K side q L J G flip) :
    Hull.Ready p.hull (values d J G u') (delivered I J q) h ∧
    (flip = true → (delivered I J q).length = 1) := by
  have live (i) (m : i ∈ x.hull.map Loc.addr) : i ∈ h.keys ∧ i ≠ p.hull.root :=
    a.live ((List.map_subset (f:=Loc.addr) a.graph.hull) m)
  refine ⟨⟨⟨a.graph.simple.sublist a.interval,
    fun i m => (live i (a.interval.subset m)).1⟩,
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some a.graph.header),?_,a.payload edit⟩,?_⟩
  · exact fun m => (live _ (a.interval.subset (.tail _ m))).2 rfl
  intro yes
  cases edit with
  | replace => contradiction
  | flip _ _ m => simp [delivered,Tie.visible_point m]

end Mounted

end DCH.Unified.Merger.PhysMergerFinal.Finish
