module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Hit
public import DCH.Unified.Merger.PhysMergerFinal.Trim.AnyScanned
import Mathlib.Tactic

/-! Install the newly found equality regardless of the physical splitter
layout. The operation retains the untouched sites and the entire exterior
and accounts for each released storage address. -/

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

def hitFee := Trim.Joined.overhead + 100

def onHitAny (sd back : Bool) : Machine :=
  .seq (port 27) (Trim.any sd (!back)) (program back)

structure RepairedAny (a : Enclosed w t) (z y : SiteData) (back : Bool) (s v : State)
    (n k : ℕ) : Prop where
  addr : y.addr = z.addr
  cur : bankRegs v 0 = .ptr z.addr
  payload : StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr)
  frame : Contains w.ext v.heap
  installed : Installed w z y back v n
  queue : ∃ xs ys, w.sites = xs ++ z::ys ∧ Worklist v.heap (xs ++ y::ys) ∧
    ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
    k + coreOracleCost * (z.inner.length - y.inner.length) + archiveReserve (xs ++ y::ys) ≤
      archiveReserve w.sites + hitFee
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

theorem Rows.domain (rows : Rows h z back l) (q : Exact.Query) :
    (write h z back l q).keys = h.keys := by
  obtain ⟨_,lk⟩ := rows.desc
  have one := Finmap.mem_of_lookup_eq_some lk
  have two := Finmap.mem_of_lookup_eq_some rows.data
  ext i
  simp only [write,Finmap.mem_keys,Finmap.mem_insert]
  exact ⟨fun m => m.elim (fun e => e.symm ▸ one)
    (fun k => k.elim (fun e => e.symm ▸ two) id),fun m => .inr (.inr m)⟩

theorem hitAny_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hp : s.heap = t.heap) (head : bankRegs s 0 = .ptr z.addr)
    (hit : bankRegs s 6 ≠ .nil) :
    ∃ v k y, (onHitAny (!b) back).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      RepairedAny a z y back s v n k := by
  obtain ⟨xs,ys,queue,u,k,y,g,next,first,keep,cur,change,pay,work,nd,inc,done,colors,bill⟩ :=
    scan.any_runs a mem hp head hit
  obtain ⟨q,l,load,link⟩ := fixed mem done
  have lo := change.lo
  have hi := change.hi
  have addr := change.addr
  have live : Live y back l := ⟨nd_site nd,by
    rw [DisjointCoreFront.boundary,lo,hi];exact link⟩
  have ptr : bankRegs u 0 = .ptr y.addr := by rw [addr];exact cur
  have rows := live.rows work pay
  obtain ⟨v,second,bank,out⟩ := program_runs rows ptr load.1 (load.cache inc)
  have finish := installed done load bank lo hi l
  let d := update y back l q
  have fixedAddr : d.addr = z.addr := by cases back <;> exact addr
  have fixedReserve : siteReserve d = siteReserve y := by cases back <;> rfl
  have inner : d.inner = y.inner := by cases back <;> rfl
  have ids : d.storage = y.storage := by cases back <;> rfl
  have same : bankRegs v 0 = bankRegs u 0 := congrFun bank (laneReg 0)
  have run : (onHitAny (!b) back).Runs s v (k+1+27) (s.size + 2*z.inner.length + 9) :=
    (Routine.seq_runs (port 27) first second).mono le_rfl (max_le le_rfl first.output_size)
  refine ⟨v,k+1+27,d,run,fixedAddr,same.trans cur,?_,?_,finish,⟨xs,ys,queue,?_,?_,?_⟩,
    fun j a b => (congrFun bank j).trans (keep j a b),inner.symm ▸ change.sublist,?_,?_,?_,?_,
    Hardware.audited run,⟨y,u,g,next,l,q,change,colors,load,live,rfl,out⟩⟩
  · rw [out];exact live.payload pay q
  · rw [out];exact outside a mem q l link inc lo hi
  · rw [out];exact live.queue work nd q
  · rw [List.flatMap_append,List.flatMap_cons,show d.ids = y.ids from live.ids q]
    rwa [List.flatMap_append,List.flatMap_cons] at nd
  · have sameReserve : archiveReserve (xs ++ d::ys) = archiveReserve (xs ++ y::ys) := by
      simp only [archiveReserve,List.map_append,List.map_cons,fixedReserve]
    rw [sameReserve,inner,hitFee]
    omega
  · rw [inner,show d.keys = y.keys by cases back <;> rfl]
    exact change.canonical
  · intro i off row rd
    have outOf : i ∉ Trim.fixed y := by
      rw [Trim.fixed,addr,lo,hi,change.owner]
      exact fun m => off (List.mem_append_left _ m)
    rw [out,away (z:=y) (back:=back) (l:=l) (i:=i) (fun e => outOf (e.symm ▸ live.mem.1)) (fun e => outOf (e.symm ▸ live.mem.2))]
    exact change.outside off rd
  · rw [out,rows.domain,ids];exact change.domain.1
  rw [out,rows.domain,ids];exact change.domain.2

theorem RepairedAny.released {k : ℕ} {a : Enclosed w t} (res : RepairedAny a z y back s v n k) :
    let P := onHitAny (!b) back
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last v),
      call.time ≤ k ∧ call.space ≤ s.size + 2*z.inner.length + 9 ∧
      ∀ i ∈ z.storage.keys \ y.storage.keys, ∃ u ∈ call.states, Hardware.Releases u i := by
  obtain ⟨last,halt,call,time,space,release⟩ := res.audit
  refine ⟨last,halt,call,time,space,?_⟩
  rw [←res.removed]
  intro i mi
  obtain ⟨m,h⟩ := Finset.mem_sdiff.mp mi
  exact release i (.inl (Finmap.mem_keys.mp m)) (fun hit => h (Finmap.mem_keys.mpr hit))

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
