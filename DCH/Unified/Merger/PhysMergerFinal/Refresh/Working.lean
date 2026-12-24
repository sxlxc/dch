module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.AnyBranch
import Mathlib.Tactic

/-! Allow the suffix of the worklist to have been repaired already. A
current cell still has its stamped payload, independent of the suffix. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


structure Working (w : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (rows : List SiteData) : Prop where
  work : Worklist g rows
  nd : (rows.flatMap SiteData.ids).Nodup
  live : ∀ i ∈ rows.flatMap SiteData.ids, i ∈ g
  inc : Contains w.ext g
  off : ∀ i ∈ rows.flatMap SiteData.ids, i ∉ w.ext

structure Active (a : Enclosed w t) (s : State) (pre : List SiteData) (z : SiteData)
    (post : List SiteData) : Prop extends Working w s.heap (pre ++ z::post) where
  src : StampedPayload w.x (!b) s.heap z (.ptr a.left.addr) (.ptr a.right.addr)

theorem Working.start (a : Enclosed w t) : Working w t.heap w.sites := by
  obtain ⟨_,core,split,frame,keys,_,_,_,work⟩ := a.frame
  have site (i) (m : i ∈ w.sites.flatMap SiteData.ids) : i ∈ core :=
    Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  refine ⟨work,w.unique,?_,a.includes_ext,?_⟩
  · intro i hit
    rw [split.eq,frame.eq]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (site _ hit))))
  exact fun i m hit => frame.sep i (site _ m) (Finmap.mem_union.mpr (.inl hit))

theorem Active.start (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (hp : s.heap = t.heap) (queue : w.sites = pre ++ z::post) : Active a s pre z post := by
  constructor
  · rw [hp,←queue]
    exact Working.start a
  rw [hp]
  exact a.stationary mem

variable {a : Enclosed w t} {mid : SiteData} {g : Heap} {l r next : Word}

theorem Working.remove (old : Working w s.heap (pre ++ z::post))
    (out : Retire.Indexed s v pre z post) : Working w v.heap (pre ++ post) := by
  have retain (i) (hit : i ∈ (pre ++ post).flatMap SiteData.ids) :
      i ∈ (pre ++ z::post).flatMap SiteData.ids ∧ i ∉ z.ids := by
    obtain ⟨y,mem,m⟩ := List.mem_flatMap.mp hit
    exact ⟨List.mem_flatMap.mpr ⟨_,by
      rcases List.mem_append.mp mem with before|after_
      · exact List.mem_append_left _ before
      exact List.mem_append_right _ (List.mem_cons_of_mem _ after_),m⟩,
      Retire.Indexed.apart old.nd mem m⟩
  refine ⟨out.work,out.unique,?_,?_,fun i m => old.off _ (retain i m).1⟩
  · intro i hit
    obtain ⟨m,off⟩ := retain i hit
    rw [←Finmap.mem_keys,out.keys,Finset.mem_sdiff,Finmap.mem_keys,List.mem_toFinset]
    exact ⟨old.live _ m,off⟩
  intro i row rd
  exact (out.outside (fun m => old.off _ m (Finmap.mem_of_lookup_eq_some rd))).trans
    (old.inc _ _ rd)

theorem Working.replace (old : Working w s.heap (pre ++ z::post))
    {x : State} (res : Trim.Replacement s x z mid g l r next)
    (same : y.ids = mid.ids) (keys : v.heap.keys = (s.heap.keys \ z.storage.keys) ∪ mid.storage.keys)
    (work : Worklist v.heap (pre ++ y::post)) (nd : ((pre ++ y::post).flatMap SiteData.ids).Nodup)
    (inc : Contains w.ext v.heap) : Working w v.heap (pre ++ y::post) := by
  have addr : Trim.fixed mid = Trim.fixed z := by
    simp only [Trim.fixed,res.addr,res.lo,res.hi,res.owner]
  have rewrite (p : SiteData) : p.ids = Trim.fixed p ++ p.storage.keys.toList := rfl
  have incl {i : ℕ} (m : i ∈ (pre ++ y::post).flatMap SiteData.ids) :
      i ∈ (pre ++ z::post).flatMap SiteData.ids ∨ i ∈ mid.storage := by
    rw [List.flatMap_append,List.flatMap_cons,same,rewrite mid,addr] at m
    rw [List.flatMap_append,List.flatMap_cons,rewrite z]
    simp only [List.mem_append,Finset.mem_toList,Finmap.mem_keys] at m ⊢
    tauto
  obtain ⟨_,_,part,_⟩ := res.after_
  have sep {i : ℕ} (m : i ∈ mid.storage) : i ∉ w.ext := by
    intro ext
    have live : i ∈ s.heap := by
      obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ext
      exact Finmap.mem_of_lookup_eq_some (old.inc _ _ rd)
    have ne : i ∉ z.storage := fun collision => old.off i (List.mem_flatMap.mpr
      ⟨z,by simp,List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr collision))⟩) ext
    rw [res.before.eq] at live
    exact part.sep i m (Finmap.mem_insert.mpr (.inr ((Finmap.mem_union.mp live).resolve_left ne)))
  refine ⟨work,nd,?_,inc,?_⟩
  · intro i m
    rw [←Finmap.mem_keys,keys,Finset.mem_union,Finset.mem_sdiff,Finmap.mem_keys,
      Finmap.mem_keys,Finmap.mem_keys]
    by_cases storage : i ∈ mid.storage
    · exact .inr storage
    have current := old.live i ((incl m).resolve_right storage)
    refine .inl ⟨current,?_⟩
    intro bad
    rw [List.flatMap_append,List.flatMap_cons,same,rewrite mid,addr] at m
    have unique := old.nd
    rw [List.flatMap_append,List.flatMap_cons,rewrite z] at unique
    have id := Finset.mem_toList.mpr (Finmap.mem_keys.mpr bad)
    obtain ⟨_,tail,left⟩ := List.nodup_append.mp unique
    obtain ⟨inside,_,right⟩ := List.nodup_append.mp tail
    simp only [List.mem_append,Finset.mem_toList,Finmap.mem_keys] at m
    rcases m with past|((fixed|tree)|future)
    · exact left _ past _ (List.mem_append_left _ (List.mem_append_right _ id)) rfl
    · exact (List.nodup_append.mp inside).2.2 _ fixed _ id rfl
    · exact storage tree
    exact right _ (List.mem_append_right _ id) _ future rfl
  intro i m
  exact (incl m).elim (old.off i) sep

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
