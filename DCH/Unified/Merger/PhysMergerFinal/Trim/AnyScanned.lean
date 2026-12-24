module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Any
import Mathlib.Tactic

/-! Every successful inward scan permits a physical trim of the original
queue cell, including a retained joined layout. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open ColumnRay TwoPhaseEngine TwoPhaseEngine.Contact
open PerturbCmp PhysMergerStep Overlay Filter MergerBands
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {n : ℕ}


theorem Scanned.any_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hp : s.heap = t.heap) (head : bankRegs s 0 = .ptr z.addr)
    (hit : bankRegs s 6 ≠ .nil) :
    ∃ left right, w.sites = left ++ z::right ∧
    ∃ v k y g next, (Trim.any (!b) (!back)).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      Trim.Keep s v ∧ bankRegs v 0 = .ptr z.addr ∧
      Trim.Replacement s v z y g (.ptr a.left.addr) (.ptr a.right.addr) next ∧
      StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr) ∧
      Worklist v.heap (left ++ y::right) ∧ ((left ++ y::right).flatMap SiteData.ids).Nodup ∧
      Contains w.ext v.heap ∧ Trimmed w z y back v n ∧ Trim.Colors z y back ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (left ++ y::right) ≤ archiveReserve w.sites + Trim.Joined.overhead + 29 := by
  obtain ⟨vs,cut,done⟩ := scan.choice a mem hit
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  obtain ⟨left,right,queue⟩ := List.append_of_mem mz
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have src : StampedPayload w.x (!b) s.heap z (.ptr a.left.addr) (.ptr a.right.addr) := hp.symm ▸ a.stationary mem
  have uniq := Trim.cache_unique graph src.inner
  obtain ⟨rest,core,sp,frame,keys,_,_,_,work⟩ := a.frame
  have one := (List.nodup_flatMap.mp w.unique).1 z mz
  obtain ⟨g,part,read⟩ := DisjointCoreFront.separate src.storage
  obtain ⟨i,j,next,header,tree⟩ := src.header
  have hd : g.lookup z.addr = some (siteRow z i j (.ptr a.left.addr) (.ptr a.right.addr) next) :=
    (read _ (fun m => Trim.fixed_off one (i:=z.addr) (by simp [Trim.fixed]) (Finmap.mem_keys.mp m))).trans header
  have list : Worklist s.heap (left ++ z::right) := by rw [hp,←queue];exact work
  have distinct : ((left ++ z::right).flatMap SiteData.ids).Nodup := by rw [←queue];exact w.unique
  obtain ⟨v,k,y,go,keep,res,inner,colors,bill⟩ := Trim.any_runs head cut part hd src tree uniq list
  have key : bankRegs v 0 = bankRegs s 0 := keep (laneReg 0) (by decide) (by decide)
  refine ⟨left,right,queue,v,k,y,g,next,go,keep,key.trans head,res,
    res.payload one src,res.queue list distinct,res.unique distinct ?_,?_,done v y keep inner,
    by simpa using colors,?_⟩
  · intro i m
    rw [hp,sp.eq,frame.eq]
    rw [←queue] at m
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr
      (.inl (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)))))
  · intro i row rd
    have ext : i ∈ w.ext ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
    have off : i ∉ z.ids := fun m => frame.sep i
      (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨z,mz,m⟩))) ext
    exact res.outside off (hp.symm ▸ a.includes_ext i row rd)
  rw [queue]
  simp only [archiveReserve,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
