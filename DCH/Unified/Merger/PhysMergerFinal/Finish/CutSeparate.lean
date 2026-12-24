module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutBridge
import Mathlib.Tactic

/-! Both sides may share the root. Every other write of either
preparation and its renewal stays outside the other side's read set. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}


theorem other_side_cut (m : c ∈ surviving job d) (n : i ∈ c.ids)
    (a : View job d job.ext) : i ∉ limbs job (!d) := by
  intro hit
  rcases Finset.mem_insert.mp hit with rfl|hit
  · exact (List.nodup_cons.mp a.deck.choose_spec.1.distinct).1 (List.mem_flatMap.mpr ⟨_,m,n⟩)
  rcases Finset.mem_union.mp hit with hit|hit
  · obtain ⟨z,mz,id⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
    obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
    have old := (retained_mem.mp m).1
    have other := (retained_mem.mp mz).1
    have ne : c ≠ z := by
      rintro rfl
      have eq := cut_side live.graph old (List.mem_map_of_mem other)
      cases d <;> contradiction
    exact cut_off live.graph old other ne n id
  obtain ⟨v,mv,id⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
  have apart := locator_off a.deck mv (List.Subset.refl _)
  have all := List.mem_flatMap.mpr ⟨_,m,n⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at id
  rcases id with rfl | rfl
  · exact apart.1 all
  exact apart.2 all

theorem other_side_lane (m : v ∈ job.data.lane d) (a : View job (!d) job.ext) :
    v.addr ∉ limbs job (!d) := by
  obtain ⟨_,rd,_,bit,_⟩ := job.post.nodes _ _ m
  intro hit
  rcases Finset.mem_insert.mp hit with e|hit
  · obtain ⟨_,lk,ptr,_⟩ := job.post.chains.2
    rw [e] at rd
    cases Option.some.inj (rd.symm.trans lk)
    rw [bit] at ptr
    cases t : ArchivePath.archives job.data false <;> simp [t,front,TieBookWrapper.bit,optPtr] at ptr
  rcases Finset.mem_union.mp hit with hit|hit
  · exact (locator_off a.deck m (List.Subset.refl _)).1 (List.mem_toFinset.mp hit)
  obtain ⟨z,mz,id⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at id
  rcases id with eq | eq
  · obtain ⟨_,lk,_,other,_⟩ := job.post.nodes _ _ mz
    rw [eq] at rd
    cases Option.some.inj (rd.symm.trans lk)
    rw [bit] at other
    cases d <;> simp [TieBookWrapper.bit] at other
  exact cache_ne job mz m eq.symm


namespace Choice
variable {z : Choice job d} {input : z.Input} {q : Preparation (cutHeadField d) d m}

def writes (q : Preparation j d m) :=
  q.writeRows ∪ (Replay.saved q).keys ∪ Shared.changed q.plan

theorem Fits.touches (a : Fits input q) (m : i ∈ writes q) :
    (∃ c ∈ surviving job d, i ∈ c.ids) ∨ (∃ v ∈ job.data.lane d, i = v.addr) := by
  obtain ⟨v,_,_,e,_⟩ := a.plan
  have cuts (cs) (inc : cs ⊆ surviving job d) (hit : i ∈ cs.map Cut.addr) :
      ∃ c ∈ surviving job d, i ∈ c.ids := by
    obtain ⟨c,n,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,inc n,List.mem_cons_self⟩
  have loc (hit : i ∈ z.vs.map Loc.addr) : ∃ v ∈ job.data.lane d, i = v.addr := by
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,(sub_lane z.span).subset n,rfl⟩
  simp only [Choice.writes,Preparation.writeRows,Replay.saved_keys,Shared.changed,a.retired,
    a.vertices,laneTail,Slab.Plan.stop,v,e,entry,hook,Finset.mem_union,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at m
  rcases m with (((m|m)|m)|m) | (((m|m)|m)|m)
  · exact .inl (cuts _ z.inc (List.mem_of_head? m))
  · exact .inl (cuts _ z.inc (List.mem_of_getLast? m))
  · exact .inr (loc (List.mem_of_getLast? m))
  · obtain ⟨c,n,k⟩ := List.mem_flatMap.mp m
    exact .inl ⟨_,z.inc n,k⟩
  · exact .inl (cuts _ (by rw [z.pieces];simp) (List.mem_of_getLast? m))
  · exact .inl (cuts _ (by rw [z.pieces];simp) (List.mem_of_head? m))
  · exact .inr (loc (List.mem_of_getLast? m))
  exact .inr (loc m)

theorem Fits.writes_in (a : Fits input q) : writes q ⊆ limbs job d := by
  intro i m
  rcases a.touches m with ⟨_,mc,n⟩ | ⟨_,mv,rfl⟩
  · exact limb_cut mc n
  exact limb_loc mv List.mem_cons_self

theorem Fits.off (a : Fits input q) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) :
    Disjoint (writes q) (limbs job (!d)) := by
  apply Finset.disjoint_left.mpr
  intro i m
  rcases a.touches m with ⟨_,mc,n⟩ | ⟨_,mv,rfl⟩
  · exact other_side_cut mc n (view_ext actual edit d)
  exact other_side_lane mv (view_ext actual edit (!d))

theorem Fits.slab_writes (a : Fits input q) : q.plan.writeRows ⊆ limbs job d := by
  intro i m
  rcases List.mem_cons.mp (List.mem_toFinset.mp m) with eq | m
  · rw [eq,a.plan.2.2.2.1]
    exact Finset.mem_insert_self ..
  exact a.writes_in (Finset.mem_union_right _ (List.mem_toFinset.mpr m))

theorem Fits.safe (a : Fits input q) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (m : i ∈ writes q) :
    i ∈ job.ext ∧ i ∉ limbs job (!d) :=
  ⟨Finmap.mem_keys.mp ((view_ext actual edit d).live (a.writes_in m)),
    Finset.disjoint_left.mp (a.off actual edit) m⟩

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
