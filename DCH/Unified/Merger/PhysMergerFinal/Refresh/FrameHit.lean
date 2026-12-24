module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.AnyHit
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Replace
import Mathlib.Tactic

/-! A contact repair needs the current queue frame. The remainder of the
heap may contain earlier repairs, including changes on the same site. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {pre post : List SiteData} {vs : List Loc}

structure RepairFrame (a : Enclosed w t) (pre : List SiteData) (z y : SiteData)
    (post : List SiteData) (back : Bool) (s v : State) (k : ℕ) : Prop where
  addr : y.addr = z.addr
  cur : bankRegs v 0 = .ptr z.addr
  payload : StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr)
  frame : Contains w.ext v.heap
  queue : Worklist v.heap (pre ++ y::post) ∧ ((pre ++ y::post).flatMap SiteData.ids).Nodup ∧
    k + coreOracleCost * (z.inner.length - y.inner.length) + archiveReserve (pre ++ y::post) ≤
      archiveReserve (pre ++ z::post) + hitFee
  live : Trim.Occupied v.heap (pre ++ y::post)
  off : ∀ i ∈ w.ext, i ∉ y.ids
  keep : Trim.Keep s v
  sublist : y.inner.Sublist z.inner
  canonical : z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner
  away : ∀ i ∉ z.ids, ∀ row, s.heap.lookup i = some row → v.heap.lookup i = some row
  domain : v.heap.keys = (s.heap.keys \ z.storage.keys) ∪ y.storage.keys
  removed : s.heap.keys \ v.heap.keys = z.storage.keys \ y.storage.keys
  audit : Hardware.Audited (onHitAny (!b) back) s v k (s.size + 2*z.inner.length + 9)
  stage : ∃ mid u g next l q, Trim.Replacement s u z mid g (.ptr a.left.addr) (.ptr a.right.addr) next ∧
    Trim.Colors z mid back ∧ Loaded w back u q ∧ Live mid back l ∧
    y = update mid back l q ∧ v.heap = write u.heap mid back l q

structure RepairedIn (a : Enclosed w t) (pre : List SiteData) (z y : SiteData)
    (post : List SiteData) (back : Bool) (s v : State) (n k : ℕ) : Prop
    extends RepairFrame a pre z y post back s v k where
  installed : Installed w z y back v n

theorem initial_off (a : Enclosed w t) (mem : z ∈ stream false w.hist) :
    ∀ i ∈ w.ext, i ∉ z.ids := by
  obtain ⟨_,_,_,frame,keys,_⟩ := a.frame
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  intro i mi m
  exact frame.sep i
    (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨z,mz,m⟩)))
    (Finmap.mem_union.mpr (.inl mi))

theorem repair_runs {P : SiteData → State → Prop} (a : Enclosed w t)
    (head : bankRegs s 0 = .ptr z.addr) (cut : Trim.Choice z (!back) s vs)
    (src : StampedPayload w.x (!b) s.heap z (.ptr a.left.addr) (.ptr a.right.addr))
    (work : Worklist s.heap (pre ++ z::post))
    (distinct : ((pre ++ z::post).flatMap SiteData.ids).Nodup)
    (live : Trim.Occupied s.heap (pre ++ z::post))
    (inc : Contains w.ext s.heap) (off : ∀ i ∈ w.ext, i ∉ z.ids)
    (ready : ∀ u mid, Trim.Keep s u → mid.inner = vs →
      mid.lo = z.lo → mid.hi = z.hi →
      ∃ q l, Loaded w back u q ∧ (boundary z back).line = some l ∧
        ∀ v, saved v = saved u → P (update mid back l q) v) :
    ∃ v k y, (onHitAny (!b) back).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      RepairFrame a pre z y post back s v k ∧ P y v := by
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have uniq := Trim.cache_unique graph src.inner
  obtain ⟨u,k,y,g,next,first,keep,cur,change,pay,items,colors,work',nd,alive,bill⟩ :=
    Trim.replace_runs head cut src uniq work distinct live
  have lo := change.lo
  have hi := change.hi
  have addr := change.addr
  obtain ⟨q,l,load,link,apply_⟩ := ready u y keep items lo hi
  have live : Live y back l := ⟨nd_site nd,by
    rw [DisjointCoreFront.boundary,lo,hi];exact link⟩
  have ptr : bankRegs u 0 = .ptr y.addr := by rw [addr];exact cur
  have rows := live.rows work' pay
  have ext : Contains w.ext u.heap := fun i row rd =>
    change.outside (off _ (Finmap.mem_of_lookup_eq_some rd)) (inc _ _ rd)
  obtain ⟨v,second,bank,out⟩ := program_runs rows ptr load.1 (load.cache ext)
  let d := update y back l q
  have fixedAddr : d.addr = z.addr := by cases back <;> exact addr
  have fixedReserve : siteReserve d = siteReserve y := by cases back <;> rfl
  have inner : d.inner = y.inner := by cases back <;> rfl
  have ids : d.storage = y.storage := by cases back <;> rfl
  have same : bankRegs v 0 = bankRegs u 0 := congrFun bank (laneReg 0)
  have run : (onHitAny (!b) back).Runs s v (k+1+27) (s.size + 2*z.inner.length + 9) :=
    (Routine.seq_runs (port 27) first second).mono le_rfl (max_le le_rfl first.output_size)
  have keep_ (i) (diff : i ∉ z.ids) (row : Row) (rd : s.heap.lookup i = some row) :
      v.heap.lookup i = some row := by
    have outOf : i ∉ Trim.fixed y := by
      rw [Trim.fixed,addr,lo,hi,change.owner]
      exact fun m => diff (List.mem_append_left _ m)
    rw [out,away (z:=y) (back:=back) (l:=l) (i:=i)
      (fun e => outOf (e.symm ▸ live.mem.1)) (fun e => outOf (e.symm ▸ live.mem.2))]
    exact change.outside diff rd
  have list : (pre ++ d::post).flatMap SiteData.ids = (pre ++ y::post).flatMap SiteData.ids := by
    rw [List.flatMap_append,List.flatMap_cons,show d.ids = y.ids from live.ids q,
      List.flatMap_append,List.flatMap_cons]
  refine ⟨v,k+1+27,d,run,?_,apply_ v bank⟩
  refine ⟨fixedAddr,same.trans cur,?_,fun i _ rd =>
    keep_ i (off i (Finmap.mem_of_lookup_eq_some rd)) _ (inc _ _ rd),
    ⟨?_,list.symm ▸ nd,?_⟩,?_,?_,
    fun j a b => (congrFun bank j).trans (keep j a b),inner.symm ▸ change.sublist,?_,keep_,?_,?_,
    Hardware.audited run,⟨y,u,g,next,l,q,change,by simpa using colors,load,live,rfl,out⟩⟩
  · rw [out];exact live.payload pay q
  · rw [out];exact live.queue work' nd q
  · have sameReserve : archiveReserve (pre ++ d::post) = archiveReserve (pre ++ y::post) := by
      simp only [archiveReserve,List.map_append,List.map_cons,fixedReserve]
    rw [sameReserve,inner,hitFee]
    omega
  · intro i m
    rw [←Finmap.mem_keys,out,rows.domain,Finmap.mem_keys]
    exact alive i (list ▸ m)
  · intro i mi
    rw [show d.ids = y.ids from live.ids q]
    intro hit
    rcases List.mem_append.mp hit with fixed|store
    · have old : Trim.fixed y = Trim.fixed z := by simp only [Trim.fixed,addr,lo,hi,change.owner]
      exact off i mi (List.mem_append_left _ (show i ∈ Trim.fixed z by rw [←old];exact fixed))
    obtain ⟨_,_,sp,_⟩ := change.after_
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mi
    have before : i ∈ s.heap := Finmap.mem_of_lookup_eq_some
      (inc i _ rd)
    rw [change.before.eq] at before
    have outStore : i ∉ z.storage := fun h =>
      off i mi (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr h)))
    exact sp.sep _ (Finmap.mem_keys.mp (Finset.mem_toList.mp store))
      (Finmap.mem_insert.mpr (.inr ((Finmap.mem_union.mp before).resolve_left outStore)))
  · rw [inner,show d.keys = y.keys by cases back <;> rfl]
    exact change.canonical
  · rw [out,rows.domain,ids];exact change.domain.1
  rw [out,rows.domain,ids];exact change.domain.2

theorem hitAnyFrame_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (head : bankRegs s 0 = .ptr z.addr)
    (hit : bankRegs s 6 ≠ .nil)
    (src : StampedPayload w.x (!b) s.heap z (.ptr a.left.addr) (.ptr a.right.addr))
    (work : Worklist s.heap (pre ++ z::post))
    (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup)
    (live : Trim.Occupied s.heap (pre ++ z::post)) (inc : Contains w.ext s.heap) :
    ∃ v k y, (onHitAny (!b) back).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      RepairedIn a pre z y post back s v n k := by
  obtain ⟨vs,cut,done⟩ := scan.choice a mem hit
  obtain ⟨v,k,y,go,frame,out⟩ := repair_runs (P:=fun y v => Installed w z y back v n)
    a head cut src work nd live inc (initial_off a mem) (by
      intro u mid keep shape lo hi
      have ok := done u mid keep shape
      obtain ⟨q,l,load,link⟩ := fixed mem ok
      exact ⟨q,l,load,link,fun _ bank => installed ok load bank lo hi l⟩)
  exact ⟨v,k,y,go,frame,out⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
