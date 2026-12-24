module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Any
import Mathlib.Tactic

/-! A second contact need only refer to the current heap. The result is
again a legal input for the same operation on either side. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open scoped Classical

variable {s t : State} {z y : SiteData} {l r w : Word} {v : Loc}
  {vs : List Loc} {east : Bool} {f : Heap} {x : Data} {sd : Bool}
  {xs ys : List SiteData}

def Occupied (h : Heap) (zs : List SiteData) :=
  ∀ i ∈ zs.flatMap SiteData.ids, i ∈ h

theorem Replacement.occupied (res : Replacement s t z y f l r w)
    (nd : ((xs ++ z::ys).flatMap SiteData.ids).Nodup)
    (live : Occupied s.heap (xs ++ z::ys)) : Occupied t.heap (xs ++ y::ys) := by
  intro i m
  rw [List.flatMap_append,List.flatMap_cons] at m
  have interior : i ∈ y.storage.keys.toList → i ∈ t.heap := by
    obtain ⟨_,_,sp,_⟩ := res.after_
    intro h
    rw [sp.eq]
    exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Finset.mem_toList.mp h)))
  have old : i ∈ (xs ++ z::ys).flatMap SiteData.ids ∨ i ∈ y.storage.keys.toList := by
    have eq : y.ids = fixed z ++ y.storage.keys.toList := by
      rw [show y.ids = fixed y ++ y.storage.keys.toList from rfl]
      simp only [fixed,res.addr,res.lo,res.hi,res.owner]
    rw [eq] at m
    rw [List.flatMap_append,List.flatMap_cons,show z.ids = fixed z ++ z.storage.keys.toList from rfl]
    simp only [List.mem_append] at m ⊢
    tauto
  by_cases yStore : i ∈ y.storage.keys.toList
  · exact interior yStore
  have off : i ∉ z.storage := by
    rw [List.flatMap_append,List.flatMap_cons,List.nodup_append,List.nodup_append] at nd
    intro storage
    have mi : i ∈ z.ids := List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr storage))
    rcases List.mem_append.mp m with hit|hit
    · exact nd.2.2 i hit i (List.mem_append_left _ mi) rfl
    rcases List.mem_append.mp hit with hit|hit
    · have eq : y.ids = fixed z ++ y.storage.keys.toList := by
        rw [show y.ids = fixed y ++ y.storage.keys.toList from rfl]
        simp only [fixed,res.addr,res.lo,res.hi,res.owner]
      rw [eq] at hit
      exact fixed_off nd.2.1.1 ((List.mem_append.mp hit).resolve_right yStore) storage
    exact nd.2.1.2.2 i mi i hit rfl
  apply Finmap.mem_keys.mp
  rw [res.domain.1]
  exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
    ⟨Finmap.mem_keys.mpr (live _ (old.resolve_right yStore)),fun h => off (Finmap.mem_keys.mp h)⟩))

theorem replace_runs (cur : bankRegs s 0 = .ptr z.addr) (choose : Choice z east s vs)
    (src : StampedPayload x sd s.heap z l r) (nd : (z.inner.map Loc.cache).Nodup)
    (work : Worklist s.heap (xs ++ z::ys))
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup)
    (live : Occupied s.heap (xs ++ z::ys)) :
    ∃ t k y g next, (any sd east).Runs s t k (s.size + 2*z.inner.length + 9) ∧
      Keep s t ∧ bankRegs t 0 = .ptr z.addr ∧ Replacement s t z y g l r next ∧
      StampedPayload x sd t.heap y l r ∧ y.inner = vs ∧ Colors z y (!east) ∧
      Worklist t.heap (xs ++ y::ys) ∧ ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
      Occupied t.heap (xs ++ y::ys) ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) + archiveReserve (xs ++ y::ys) ≤
        archiveReserve (xs ++ z::ys) + Joined.overhead + 29 := by
  have one := (List.nodup_flatMap.mp distinct).1 z (by simp)
  obtain ⟨g,part,read⟩ := DisjointCoreFront.separate src.storage
  obtain ⟨i,j,next,header,tree⟩ := src.header
  have hd : g.lookup z.addr = some (siteRow z i j l r next) :=
    (read _ (fun m => fixed_off one (i:=z.addr) (by simp [fixed]) (Finmap.mem_keys.mp m))).trans header
  obtain ⟨t,k,y,run,keep,res,inner,colors,bill⟩ := any_runs cur choose part hd src tree nd work
  have key : bankRegs t 0 = bankRegs s 0 := keep (laneReg 0) (by decide) (by decide)
  refine ⟨t,k,y,g,next,run,keep,key.trans cur,res,res.payload one src,inner,colors,
    res.queue work distinct,res.unique distinct live,res.occupied distinct live,?_⟩
  simp only [archiveReserve,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
