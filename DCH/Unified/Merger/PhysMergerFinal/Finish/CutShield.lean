module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutScope
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutTable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLocator
import Mathlib.Tactic

/-! Bridge installation rewrites search nodes and incidence rows.
The two shortcut preparations borrow neither kind of row. -/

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


theorem lane_away (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : i ∈ limbs job d) : Away job.data i := by
  intro side hit
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
  obtain ⟨pre,tail,span⟩ := List.append_of_mem mv
  obtain ⟨a,c,_,_,rd⟩ := TaggedLane.read (job.post.tagged side) span
  rcases Finset.mem_insert.mp m with eq | m
  · have graph := (view_ext actual edit true).deck
    obtain ⟨_,lk,fields⟩ := graph.head
    rw [eq] at rd
    cases Option.some.inj (lk.symm.trans rd)
    change Word.ptr v.addr = optPtr (List.map Cut.addr (surviving job true)).head? at fields
    cases e : (List.map Cut.addr (surviving job true)).head? with
    | none => rw [e] at fields;contradiction
    | some j =>
      rw [e] at fields
      have key := Word.ptr.inj fields
      exact (locator_off graph mv (List.Subset.refl _)).1
        ((Cut.addr_sub _).subset (key.symm ▸ List.mem_of_head? e))
  rcases Finset.mem_union.mp m with m | m
  · obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    have graph := view_ext actual edit d
    simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with eq | eq | eq
    · obtain ⟨_,lk,ptr,_⟩ := graph.deck.payload mc
      rw [eq] at rd
      cases Option.some.inj (lk.symm.trans rd)
      exact Word.noConfusion (show Word.scalar _ = Word.ptr _ from ptr)
    · rw [eq,(graph.defs _ mc).1] at rd
      exact Word.noConfusion (show Word.nil = Word.ptr _ from congrFun (Option.some.inj rd) 7)
    rw [eq,(graph.defs _ mc).2] at rd
    exact Word.noConfusion (show Word.nil = Word.ptr _ from congrFun (Option.some.inj rd) 7)
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with eq | eq
  · obtain ⟨_,lk,tag,_⟩ := job.post.nodes d z mz
    rw [eq] at rd
    cases Option.some.inj (lk.symm.trans rd)
    change Word.scalar _ = optPtr z.base at tag
    cases e : z.base <;> simp [e,optPtr] at tag
  obtain ⟨_,lk,fields,_⟩ := cache_fields job mz
  rw [eq] at rd
  cases Option.some.inj (lk.symm.trans rd)
  have key : optPtr (pre.getLast?.map Loc.node) = TieBookWrapper.bit z.side := fields 3 (by decide)
  cases e : pre.getLast?.map Loc.node <;> simp [e,optPtr,TieBookWrapper.bit] at key

def Located (job : Work root I J K G u b flip p xs h f src out) (tab : IncidentTable) :=
  ∀ v ∈ job.data.all, ∃ actual : IncidentRec,
    TaggedLane.ViewIndex job.ext v actual (TaggedLane.MaskedAt job.x h v) ∧ (tab v).addr = actual.addr

theorem table_away (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (indexed : Located job tab) (m : i ∈ limbs job d) : OutsideTable job.data tab i := by
  intro v mv eq
  obtain ⟨sd,n⟩ := side_of_all mv
  obtain ⟨u,⟨⟨_,rd,ptr,_⟩,lk⟩,id⟩ := indexed _ mv
  rw [id] at eq
  subst i
  have off := index_away actual edit n rd ptr
  rcases Finset.mem_insert.mp m with eq | m
  · exact off (List.mem_cons.mpr (.inl eq))
  rcases Finset.mem_union.mp m with m | m
  · obtain ⟨c,mc,key⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    exact off (.tail _ (List.mem_flatMap.mpr ⟨_,Cut.both (retained_mem.mp mc).1,key⟩))
  obtain ⟨z,mz,key⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with eq | eq
  · obtain ⟨_,hit,_,bit,_⟩ := job.post.nodes d z mz
    rw [eq] at lk
    cases Option.some.inj (hit.symm.trans lk)
    change optPtr u.originLeftSite = TieBookWrapper.bit d at bit
    cases e : u.originLeftSite <;> simp [e,optPtr,TieBookWrapper.bit] at bit
  obtain ⟨_,hit,fields,_⟩ := cache_fields job mz
  rw [eq] at lk
  cases Option.some.inj (hit.symm.trans lk)
  have bit : optPtr u.contactLeft = Word.scalar z.point.pt.1 := fields 0 (by decide)
  cases e : u.contactLeft <;> simp [e,optPtr] at bit

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
