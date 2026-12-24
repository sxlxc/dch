module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPrepare
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PrepFrame
import Mathlib.Tactic

/-! The two preparations can share their root. Every other address a
side uses is disjoint from both fences and the lane tail of the other. -/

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

def limbs (job : Work root I J K G u b flip p xs h f src out) (d : Bool) : Finset ℕ :=
  insert root (((surviving job d).flatMap Cut.ids).toFinset ∪
    ((job.data.lane d).flatMap fun v => [v.addr,v.cache]).toFinset)

structure View (job : Work root I J K G u b flip p xs h f src out) (d : Bool) (g : Heap) :
    Prop where
  deck : Shadow root d (surviving job d) g
  defs : Cuts.Definitions g (surviving job d)
  lane : Visible job d g

theorem view_ext (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (d : Bool) : View job d job.ext :=
  ⟨surviving_shadow actual edit d,surviving_definitions job d,fun _ _ => ⟨rfl,rfl⟩⟩

theorem View.live (a : View job d g) : limbs job d ⊆ g.keys := by
  intro i m
  rw [Finmap.mem_keys]
  rcases Finset.mem_insert.mp m with rfl|m
  · obtain ⟨_,rd,_⟩ := a.deck.head
    exact Finmap.mem_of_lookup_eq_some rd
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨c,mc,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    obtain ⟨_,rd,_⟩ := a.deck.payload mc
    simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact Finmap.mem_of_lookup_eq_some rd
    · exact Finmap.mem_of_lookup_eq_some (a.defs c mc).1
    exact Finmap.mem_of_lookup_eq_some (a.defs c mc).2
  obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · obtain ⟨_,rd,_⟩ := job.post.nodes d v mv
    exact Finmap.mem_of_lookup_eq_some ((a.lane v mv).1.trans rd)
  obtain ⟨_,rd,_⟩ := cache_fields job mv
  exact Finmap.mem_of_lookup_eq_some ((a.lane v mv).2.trans rd)

theorem limb_cut (m : c ∈ surviving job d) (n : i ∈ c.ids) : i ∈ limbs job d :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,m,n⟩)))

theorem limb_loc (m : v ∈ job.data.lane d) (n : i ∈ [v.addr,v.cache]) : i ∈ limbs job d :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,m,n⟩)))

theorem View.move (a : View job d g) (same : BackChain.Agrees g k (limbs job d)) :
    View job d k := by
  refine ⟨a.deck.trans ⟨.of_eq (same root (Finset.mem_insert_self ..)),fun c mc =>
    .of_eq (same _ (limb_cut mc List.mem_cons_self))⟩,?_,?_⟩
  · intro c mc
    exact ⟨(same _ (limb_cut mc (by simp [Cut.ids]))).trans (a.defs c mc).1,
      (same _ (limb_cut mc (by simp [Cut.ids]))).trans (a.defs c mc).2⟩
  intro v mv
  exact ⟨(same _ (limb_loc mv (by simp))).trans (a.lane v mv).1,
    (same _ (limb_loc mv (by simp))).trans (a.lane v mv).2⟩

theorem View.sub (a : View job d g) (sub : HeapSub g k) : View job d k := by
  apply a.move
  intro i m
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.live m))
  exact (sub _ _ lk).trans lk.symm

theorem off_true_cut (m : c ∈ surviving job false) (n : i ∈ c.ids)
    (a : View job false job.ext) : i ∉ limbs job true := by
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
      exact Bool.false_ne_true (cut_side live.graph old (List.mem_map_of_mem other))
    exact cut_off live.graph old other ne n id
  obtain ⟨v,mv,id⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
  have apart := locator_off a.deck mv (List.Subset.refl _)
  have all := List.mem_flatMap.mpr ⟨_,m,n⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at id
  rcases id with rfl | rfl
  · exact apart.1 all
  exact apart.2 all

theorem off_true_lane (m : v ∈ job.data.lane false) (a : View job true job.ext) :
    v.addr ∉ limbs job true := by
  obtain ⟨_,rd,_,bit,_⟩ := job.post.nodes _ _ m
  intro hit
  rcases Finset.mem_insert.mp hit with e|hit
  · obtain ⟨_,lk,ptr,_⟩ := job.post.chains.2
    rw [e] at rd
    cases Option.some.inj (rd.symm.trans lk)
    rw [bit] at ptr
    cases t : archives job.data false <;> simp [t,front,TieBookWrapper.bit,optPtr] at ptr
  rcases Finset.mem_union.mp hit with hit|hit
  · exact (locator_off a.deck m (List.Subset.refl _)).1 (List.mem_toFinset.mp hit)
  obtain ⟨z,mz,id⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at id
  rcases id with eq | eq
  · obtain ⟨_,lk,_,other,_⟩ := job.post.nodes _ _ mz
    rw [eq] at rd
    cases Option.some.inj (rd.symm.trans lk)
    rw [bit] at other
    simp [TieBookWrapper.bit] at other
  exact cache_ne job mz m eq.symm

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
