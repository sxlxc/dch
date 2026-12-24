module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingRecord
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingDiscover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open FingerTree24SplitJoin (Rep)
open SplitterFast (fastSplitter)
open GuardWindowBridge Schedule
open scoped Classical

def reset : Step R_tp 10 := .seqList [
  .clear (slot (Emit.source 0)),.clear (slot (Emit.source 1)),.clear (slot (Emit.source 2))]

def emit (b : Bool) : Machine :=
  .seq (port 27) ((discover b).toRoutine (port 27))
    (.seq (port 27) (walkSiteRoutine b)
      (.seq (port 27) (finish b) (reset.toRoutine (port 27))))

variable {s u : State} {f phy : Heap} {z y : SiteData} {b : Bool} {c : Contact} {v : Loc}
    {pool : Finset Point} {es : Entries} {events : List Event} {p q l r w : Word}

private theorem saved_put (t : State) (i j : Fin R_core) (val : Word) :
    saved (t.put (slot i) val) j = if j = i then val else saved t j := by
  split
  · subst j;exact Function.update_self ..
  next ne =>
    exact Function.update_of_ne
      (show slot j ≠ slot i from fun h => ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))) ..

theorem reset_runs (a : Discovery s f z b c v)
    (res : Result u z y b c l r w)
    (keep : ∀ i, i ≠ Emit.source 3 → saved u i = saved (staged s c b) i) :
    ∃ t, (reset.toRoutine (port 27)).Runs u t 5 u.size ∧ Result t z y b c l r w ∧
      t.heap = u.heap ∧ saved t (Emit.source 3) = saved u (Emit.source 3) ∧
      ∀ i, i ≠ Emit.source 3 → saved t i = saved s i := by
  let t := ((u.put (slot (Emit.source 0)) .nil).put (slot (Emit.source 1)) .nil).put
    (slot (Emit.source 2)) .nil
  have ev : reset.exec u = some t := rfl
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl,by simp +decide [t,saved_put],?_⟩
  · obtain ⟨phy,pool,es,xs,m,seq,nd,head,size⟩ := res.stream
    refine ⟨res.inv,res.changed,res.other,?_,res.bound,res.line,res.tree,
      phy,pool,es,xs,m,seq,nd,?_,size⟩
    · change t.reg (port 0) = _
      simp only [t,Store.put,Function.update_of_ne (apart _ _).symm]
      exact res.head
    simpa +decide only [t,saved_put,ite_false] using head
  intro i ne
  cases b <;> simp only [t,saved_put,keep i ne,staged,Bool.false_eq_true,ite_true,ite_false] <;>
    split_ifs <;> first | rfl | subst i;exact (a.blank _ (by decide)).symm

theorem emit_runs {n : ℕ} {pre xs : SplitterIO.Entries} {x : ℝ × Word}
    {vs : List Loc} {ks : List ℝ}
    (a : Discovery s f z b c v)
    (issueData : NewIssue s f z b c v phy pool es events)
    (pos : (low s).reg 0 = .ptr z.addr) (head : f.lookup z.addr = some (siteRow z p q l r))
    (cursor : saved s anchor = .ptr z.addr) (target : saved s (arg 7) = x.2)
    (tail : saved s (arg 8) = w) (live : x.2 ≠ .nil) (first : ∀ y ∈ pre, y.2 ≠ x.2)
    (rep : Rep z.handle p q z.entries n z.storage) (part : Split s.heap z.storage f)
    (phi : z.splitterPhi = fastSplitter.openPhi z.entries n)
    (cut : z.entries = traversal b (pre ++ x::xs)) (len : z.keys.length = z.inner.length)
    (rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal b xs)
    (size : ks.length = vs.length) :
    ∃ t k y, (emit b).Runs s t k (s.size+2) ∧ Result t z y b c l r w ∧
      Emitted t c b v phy pool es events ∧ y.inner.length < z.inner.length ∧
      (∀ i, i ≠ Emit.source 3 → saved t i = saved s i) ∧
      k + siteReserve y ≤ siteReserve z ∧ y.addr = z.addr := by
  have sub : Seed.Contains f s.heap := fun _ _ lk => (swapSplit part).read lk
  obtain ⟨u,load,hp,bank,ptr⟩ := discover_runs a pos head sub
  have fresh : c.query.sep ∉ s.heap := a.fresh.symm ▸ FingerTree24Mut.fresh_notMem_heap _
  have off : c.query.sep ∉ f := fun m => fresh (part.eq.symm ▸ Finmap.mem_union.mpr (.inr m))
  have split : Split u.heap z.storage (extend f c b v) := by
    rw [hp]
    exact swapSplit ((swapSplit part).insert
      (fun m => fresh (part.eq.symm ▸ Finmap.mem_union.mpr (.inl m))) _)
  have args (i : Fin 10) : saved u (arg i) = saved s (arg i) := by
    have ne (j : Fin 10) : arg i ≠ Emit.source j := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val = 10 + j.val at h
      omega
    simp only [bank,staged,saved_put,ne,ite_false]
  obtain ⟨m,k,h,d,j,g,e,walk,save,cur,sp,out,short,pay⟩ := walkSiteRoutine_runs ptr
    (Divide.include_insert off (divider c b v) _ _ head) ((args 0).trans cursor)
    ((args 7).trans target) live first rep split phi cut len rest size
  rw [(args 8).trans tail] at sp
  obtain ⟨t,done_,keep,res,frame,receipt⟩ := finish_runs issueData.toIssue (save.trans bank) cur ⟨rfl,rfl,rfl⟩ sp out
    (by unfold Walk.trim;rw [SiteData.entries];simp only [rest])
    (a.rows off (Finmap.mem_of_lookup_eq_some head))
  obtain ⟨r,clear,post,heap,headE_,fixed⟩ := reset_runs a res keep
  have run := Routine.seq_runs (port 27) load (Routine.seq_runs (port 27) walk
    (Routine.seq_runs (port 27) done_ clear))
  refine ⟨r,_,_,run.mono le_rfl ?_,post,?_,?_,fixed,?_,by cases b <;> rfl⟩
  · have := load.output_size
    have := walk.output_size
    have := done_.output_size
    omega
  · obtain ⟨j,same,seq,nd,top,_⟩ := receipt
    obtain ⟨left,right,key,push⟩ := issueData.prepend off same
    rw [push] at seq nd top
    refine ⟨(fixed _ (by decide)).trans (a.blank 2 (by decide)),?_,?_,
      Emit.ticket j c.query,rfl,left,right,key,headE_.trans top,heap.symm ▸ seq,nd⟩
    · rw [heap]
      exact frame _ (a.outside off (Finmap.mem_of_lookup_eq_some head)) _ (Finmap.lookup_insert _)
    rw [heap]
    exact frame _ (a.cache_outside head) _ (Divide.include_insert off _ _ _ a.opposite.1)
  · cases b <;> simp only [Contact.finish,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have same (y : SiteData) : siteReserve (c.finish y b) = siteReserve y := by cases b <;> rfl
  rw [same]
  have room := (MergerReplace.allowance (MergerReplace.oracleCost + 6 + Shadow.cost)).property
  change MergerReplace.oracleCost + 6 + Shadow.cost ≤ coreOracleCost at room
  unfold MergerReplace.oracleCost Color.clock Shadow.cost at room
  have two : 2 ≤ (Shadow.program false).cost := by
    rw [Shadow.program,Physical.BridgeCode.Script.cost,Physical.BridgeCode.Script.cost]
    omega
  have other : 2 ≤ (Shadow.program true).cost := by
    rw [Shadow.program,Physical.BridgeCode.Script.cost,Physical.BridgeCode.Script.cost]
    omega
  rw [Nat.mul_succ] at pay
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
