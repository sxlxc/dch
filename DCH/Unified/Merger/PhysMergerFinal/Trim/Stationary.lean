module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Queue
import Mathlib.Tactic

/-! Apply the physical cut to an open stationary site in the middle of
the prepared queue. A read-only search may have changed any register
before this invocation. Both location arguments refer to actual caches. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open ColumnRay TwoPhaseEngine
open PerturbCmp PhysMergerStep Overlay Filter MergerBands
open scoped Classical

namespace Trim

variable {s t : State} {z y : SiteData} {l r w : Word} {v : Loc}
  {pre post : List Loc} {back : Bool} {f : Heap} {x : Data} {sd : Bool}
  {xs ys : List SiteData}

theorem Result.payload (out : Result s t z y back pre post f l r w)
    (old : Split s.heap z.storage f) (nd : z.ids.Nodup)
    (src : StampedPayload x sd s.heap z l r) : StampedPayload x sd t.heap y l r := by
  obtain ⟨p,q,read,tree⟩ := out.header
  refine ⟨out.stored,⟨p,q,w,read,tree⟩,by simp [out.opened],?_,?_,
    out.unchanged.2.2.2.1.trans src.plain,out.length,out.sublist.trans src.inner⟩
  · rw [out.shape]; exact src.flags
  intro line hit
  rw [out.unchanged.2.1,out.unchanged.2.2.1] at hit
  have known : line.addr ∈ fixed z := by
    rcases hit with lo|hi
    · simp [fixed,show z.lo.line = some line from lo]
    simp [fixed,show z.hi.line = some line from hi]
  have ne : line.addr ≠ z.addr := by
    intro eq
    have sep := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
    rcases hit with lo|hi
    · exact (List.nodup_append.mp (List.nodup_append.mp sep).1).2.2 z.addr
        (by simp) line.addr (by simp [show z.lo.line = some line from lo]) eq.symm
    exact (List.nodup_append.mp sep).2.2 z.addr (by simp) line.addr
      (by simp [show z.hi.line = some line from hi]) eq.symm
  exact out.away old ne (fixed_off nd known) (src.lines line hit)

theorem cache_unique {root : ℕ} {h : Heap} (g : Graph x root h)
    (sub : z.inner.Sublist (x.lane sd)) : (z.inner.map Loc.cache).Nodup := by
  have lane : (x.lane sd).Sublist x.all := by
    cases sd <;> [exact List.sublist_append_left ..;exact List.sublist_append_right ..]
  have all : (x.all.map Loc.cache).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp (List.nodup_cons.mp g.unique).2).1).1).1).2.1
  exact all.sublist ((sub.trans lane).map _)

theorem stationary_runs (back : Bool) (cur : bankRegs s 0 = .ptr z.addr)
    (target : bankRegs s 6 = .ptr v.cache)
    (src : StampedPayload x sd s.heap z l r) (open_ : z.closed = false)
    (eq : z.inner = pre ++ v::post) (nd : (z.inner.map Loc.cache).Nodup)
    (work : Worklist s.heap (xs ++ z::ys))
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup)
    (live : ∀ i ∈ (xs ++ z::ys).flatMap SiteData.ids, i ∈ s.heap) :
    ∃ t k y f w, (program back).Runs s t k s.size ∧ Hardware.Audited (program back) s t k s.size ∧
      Split s.heap z.storage f ∧ z.addr ∈ f ∧ Result s t z y back pre post f l r w ∧
      StampedPayload x sd t.heap y l r ∧ Worklist t.heap (xs ++ y::ys) ∧
      ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
      k + 14 + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (xs ++ y::ys) ≤ archiveReserve (xs ++ z::ys) := by
  have one := (List.nodup_flatMap.mp distinct).1 z (by simp)
  obtain ⟨f,part,read⟩ := DisjointCoreFront.separate src.storage
  obtain ⟨p,q,w,header,tree⟩ := src.header
  have hd : f.lookup z.addr = some (siteRow z p q l r w) :=
    (read _ (fun mem => fixed_off one (i:=z.addr) (by simp [fixed]) (Finmap.mem_keys.mp mem))).trans header
  obtain ⟨t,k,y,run,audit,result,bill⟩ := program_runs back cur target part hd open_ tree eq src.length nd
  refine ⟨t,k,y,f,w,run,audit,part,Finmap.mem_of_lookup_eq_some hd,result,
    result.payload part one src,result.queue part hd work distinct,result.unique part distinct live,?_⟩
  simp only [archiveReserve,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

end Trim

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {pts : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p pts h f s out} (a : Enclosed w t)
  {z : SiteData} {v : Loc} {pre post : List Loc} {start : State}

include a

theorem Enclosed.trim_runs (back : Bool) (mem : z ∈ stream false w.hist)
    (open_ : z.closed = false) (eq : z.inner = pre ++ v::post)
    (same : start.heap = t.heap) (cur : bankRegs start 0 = .ptr z.addr)
    (target : bankRegs start 6 = .ptr v.cache) :
    ∃ xs ys, w.sites = xs ++ z::ys ∧
    ∃ end_ k y g next, (Trim.program back).Runs start end_ k start.size ∧
      Hardware.Audited (Trim.program back) start end_ k start.size ∧
      Split start.heap z.storage g ∧ z.addr ∈ g ∧
      Trim.Result start end_ z y back pre post g (.ptr a.left.addr) (.ptr a.right.addr) next ∧
      StampedPayload w.x (!b) end_.heap y (.ptr a.left.addr) (.ptr a.right.addr) ∧
      Worklist end_.heap (xs ++ y::ys) ∧ ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
      k + 14 + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (xs ++ y::ys) ≤ archiveReserve w.sites := by
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  obtain ⟨xs,ys,queue⟩ := List.append_of_mem mz
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have pay := a.stationary mem
  have uniq := Trim.cache_unique graph pay.inner
  obtain ⟨rest,core,sp,frame,keys,_,_,_,work⟩ := a.frame
  refine ⟨xs,ys,queue,?_⟩
  rw [queue]
  apply Trim.stationary_runs back cur target (same.symm ▸ pay) open_ eq uniq
  · rw [same,←queue];exact work
  · rw [←queue];exact w.unique
  intro i hit
  rw [same,sp.eq,frame.eq]
  rw [←queue] at hit
  exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr
    (.inl (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr hit)))))

end DCH.Unified.Merger.PhysMergerFinal.Start
