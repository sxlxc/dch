module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutWindow
import Mathlib.Tactic

/-! Every locator and its cache remain readable after separating the
retired interval. The marker tag is never mistaken for a surviving cut. -/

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

theorem Shadow.payload (a : Shadow root d cs h) (m : c ∈ cs) :
    ∃ row, h.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
      row 3 ≠ .scalar 1 ∧ row 4 = optPtr (c.hitSites 1) := by
  obtain ⟨_,deck,_,fields⟩ := a
  obtain ⟨_,_,lk⟩ := deck.payload _ m
  obtain ⟨r,rd,same⟩ := fields _ m _ lk
  refine ⟨r,rd,same 0 (by unfold body;decide),?_,same 4 (by unfold body;decide)⟩
  rw [same 3 (by unfold body;decide)]
  change optPtr (c.hitSites 0) ≠ _
  cases c.hitSites 0 <;> simp [optPtr]

theorem cache_fields (job : Work root I J K G u b flip p xs h f src out) (m : v ∈ job.data.lane d) :
    ∃ row, job.ext.lookup v.cache = some row ∧ (∀ j : Fin 10, j.val < 6 → row j = cacheRow v j) ∧
      row 6 = .ptr v.addr := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ((job.post.lanes d).cells _ hi).2.2.2

theorem cache_nd (job : Work root I J K G u b flip p xs h f src out) (d : Bool) :
    ((job.data.lane d).map Loc.cache).Nodup := by
  have nd := (job.post.lanes d).unique
  apply nd.of_map.map_on
  intro v mv z mz eq
  obtain ⟨_,lk,_,p⟩ := cache_fields job mv
  obtain ⟨_,rd,_,q⟩ := cache_fields job mz
  change v.cache = z.cache at eq
  rw [eq] at lk
  exact List.inj_on_of_nodup_map nd mv mz
    (Word.ptr.inj (p.symm.trans ((congrFun (Option.some.inj (lk.symm.trans rd)) 6).trans q)))

theorem cache_ne (job : Work root I J K G u b flip p xs h f src out)
    {sd : Bool} (m : v ∈ job.data.lane d) (n : z ∈ job.data.lane sd) : v.cache ≠ z.addr := by
  obtain ⟨_,lk,key,_⟩ := cache_fields job m
  obtain ⟨_,rd,base,_⟩ := job.post.nodes sd z n
  intro e
  rw [e] at lk
  have eq := (key 0 (by decide)).symm.trans ((congrFun (Option.some.inj (lk.symm.trans rd)) 0).trans base)
  change Word.scalar v.point.pt.1 = _ at eq
  cases x : z.base <;> rw [x] at eq <;> contradiction

theorem locator_off (a : Shadow root d (surviving job d) job.ext)
    {sd : Bool} (m : v ∈ job.data.lane sd) (inc : cs ⊆ surviving job d) :
    v.addr ∉ cs.flatMap Cut.ids ∧ v.cache ∉ cs.flatMap Cut.ids := by
  obtain ⟨_,lk,base,bit,_⟩ := job.post.nodes sd v m
  obtain ⟨_,rd,key,link⟩ := cache_fields job m
  have no {i : ℕ} {r : Row} (read : job.ext.lookup i = some r)
      (first : ∀ j, r 0 = .ptr j → False ∨ (∀ q, r 4 ≠ optPtr q))
      (notPoint : ∀ p, r ≠ cutPointRow p) : i ∉ cs.flatMap Cut.ids := by
    intro hit
    obtain ⟨c,mc,where_⟩ := List.mem_flatMap.mp hit
    obtain ⟨lc,rc⟩ := surviving_definitions job d c (inc mc)
    simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at where_
    rcases where_ with rfl|rfl|rfl
    · obtain ⟨_,lookup,ptr,_,flag⟩ := a.payload (inc mc)
      cases Option.some.inj (lookup.symm.trans read)
      exact (first _ ptr).elim id (fun off => off _ flag)
    · exact notPoint _ (Option.some.inj (read.symm.trans lc))
    exact notPoint _ (Option.some.inj (read.symm.trans rc))
  constructor
  · refine no lk (fun _ _ => .inr ?_) ?_
    · intro q
      rw [bit]
      cases q <;> simp [TieBookWrapper.bit,optPtr]
    intro p eq
    rw [eq] at base
    change Word.scalar p.pt.1 = _ at base
    cases e : v.base <;> rw [e] at base <;> contradiction
  refine no rd (fun j ptr => .inl ?_) ?_
  · rw [key 0 (by decide)] at ptr
    contradiction
  intro p eq
  rw [eq] at link
  contradiction

theorem member_surviving (job : Work root I J K G u b flip p xs h f src out)
    (m : c ∈ job.data.cuts d) : c.addr ∈ (surviving job d).map Cut.addr := by
  obtain ⟨z,mz,eq,_⟩ := job.post.model.cuts _ _ m
  exact List.mem_map.mpr ⟨z,mz,eq.symm⟩

theorem live_owner (a : Shadow root d (surviving job d) job.ext)
    (inc : cs ⊆ surviving job d) (m : i ∈ (surviving job d).map Cut.addr)
    (n : i ∉ cs.map Cut.addr) :
    i ∉ cs.flatMap Cut.ids ∧ ∃ r, job.ext.lookup i = some r ∧ r 3 ≠ .scalar 1 := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,lk,key,tag,_⟩ := a.payload mz
  refine ⟨?_,_,lk,tag⟩
  intro hit
  obtain ⟨c,mc,k⟩ := List.mem_flatMap.mp hit
  have no {p} (rd : job.ext.lookup z.addr = some (cutPointRow p)) : False :=
    Cut.no_ptr ((congrFun (Option.some.inj (rd.symm.trans lk)) 0).trans key)
  obtain ⟨lc,rc⟩ := surviving_definitions job d c (inc mc)
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with eq|eq|eq
  · exact n (eq.symm ▸ List.mem_map_of_mem mc)
  · exact no (eq.symm ▸ lc)
  exact no (eq.symm ▸ rc)

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
