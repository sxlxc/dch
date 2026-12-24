module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pending
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pause
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Cleanup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false rows_union_comm rows_disjoint_comm)
open Shadow (lineWord)
open Archive (suspend clean Detached)
open FingerTree24SplitJoin (Rep)

variable {s : State} {z : SiteData} {f : Heap} {c : ProtectedColoring z.entries.length}

theorem swapSplit {h g : Heap} (sp : Split h g f) : Split h f g :=
  ⟨sp.eq.trans (rows_union_comm sp.sep),rows_disjoint_comm sp.sep⟩

theorem Archive.Detached.clean_split {h g : Heap} (rows : Detached f z) (sp : Split h g f)
    (root : Word) (q : ℕ) (p n : Word) :
    let y := suspend z root q g
    Split (clean h y p n) g (clean f y p n) := by
  intro y
  have mem {i row} (l : f.lookup i = some row) : i ∉ g :=
    fun m => sp.sep i m (Finmap.mem_of_lookup_eq_some l)
  obtain ⟨⟨_,_,_,_,_,head⟩,⟨_,lo⟩,⟨_,hi⟩,_⟩ := rows
  exact swapSplit ((((swapSplit sp).insert (mem lo) (boundRow y.lo)).insert (mem hi)
    (boundRow y.hi)).insert (mem head) (siteRow y p n))

def probeTransition (closed : Bool) : Machine :=
  .seq (port 27) (queryRoutine closed)
    (ifEq (port 29) (slot (arg 9)) Archive.pause releaseHeader)

/-- In the split case both open root/finger triples and the pivot remain
in the splitter ports. The old site's storage has been transferred. -/
def ProbeResult (s t : State) (z : SiteData) (c : ProtectedColoring z.entries.length)
    (f : Heap) (w : ℕ) : Prop :=
  ((∀ i, ¬c.Uncolored i) ∧ ∃ root q h, let y := suspend z root q h
    fastSplitter.closed root z.entries c q h ∧
    Split t.heap h (clean f y (saved s (arg 2)) (saved s (arg 3))) ∧
    t.heap.lookup y.addr = some (siteRow y (saved s (arg 2)) (saved s (arg 3))) ∧
    (low t).reg 0 = .ptr z.addr ∧ w + siteReserve y ≤ siteReserve z + probeFee + 35) ∨
  (z.addr ∉ t.heap ∧ ∃ i x l r p q, c.Uncolored i ∧
    (z.entries.take i).getLast? = some x ∧ (z.entries.drop (i-1)).head? = some x ∧
    t.reg (port 2) = .scalar x.1 ∧ t.reg (port 3) = x.2 ∧
    Split t.heap (l ∪ r) (f.erase z.addr) ∧ l.Disjoint r ∧
    Rep (t.reg (port 0)) (t.reg (port 24)) (t.reg (port 25)) (z.entries.take i) p l ∧
    Rep (t.reg (port 7)) (t.reg (port 8)) (t.reg (port 9)) (z.entries.drop (i-1)) q r ∧
    w + archiveReserve [takeSite z i l (fastSplitter.openPhi (z.entries.take i) p)
      (t.reg (port 0)),dropSite z i r (fastSplitter.openPhi (z.entries.drop (i-1)) q)
      (t.reg (port 7))] ≤ siteReserve z + probeFee + 3)

theorem probeTransition_runs (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (rep : atTree s z c) (sp : Split s.heap z.storage f) (rows : Detached f z)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
      (lineWord (facingLine z.hi)) z.entries c) :
    ∃ t w, (probeTransition z.closed).Runs s t w
        (s.size+1+fastSplitter.C*(1+z.entries.length)) ∧
      saved t = saved s ∧ ProbeResult s t z c f w := by
  obtain ⟨u,q,k,one,keep,reply,fee⟩ := queryRoutine_runs cur rep sp rows.headers oracle
  have here : saved u anchor = .ptr z.addr := by rw [keep,cur]
  have zero : u.reg (slot (arg 9)) = .nil := by change saved u _ = _;rw [keep,nil]
  have sz := one.output_size
  rcases reply with ⟨flag,cov,h,hp,dis,tree⟩|⟨flag,i,x,l,r,p,j,hit,a,b,key,val,hp,d,dis,lt,rt,eq⟩
  · have part : Split u.heap h f := ⟨hp,dis⟩
    obtain ⟨t,two,bank,heap,ptr⟩ := Archive.pause_runs here (rows.lift part)
      (by rw [keep,flags]) q h
    have test : u.reg (port 29) = u.reg (slot (arg 9)) := zero.symm ▸ flag
    have go := ifEq_true (Q:=releaseHeader) test two
    rw [keep] at heap
    refine ⟨t,_,(Routine.seq_runs (port 27) one go).mono le_rfl (by omega),bank.trans keep,
      .inl ⟨cov,u.reg (port 0),q,h,tree,?_,?_,ptr,?_⟩⟩
    · rw [heap];exact rows.clean_split part _ _ _ _
    · rw [heap];exact Finmap.lookup_insert _
    change k+1+(33+1) + (rate_sp*q + I_walk*z.inner.length) ≤ _
    rw [Nat.mul_succ] at fee
    omega
  have part : Split u.heap (l ∪ r) f := ⟨hp,dis⟩
  obtain ⟨_,_,_,_,_,lk⟩ := rows.header
  obtain ⟨t,two,heap,_,regs⟩ := releaseHeader_runs here ((swapSplit part).read lk)
  have test : u.reg (port 29) ≠ u.reg (slot (arg 9)) := by
    rw [zero,show u.reg (port 29) = .scalar 1 from flag];simp
  have go := ifEq_false (P:=Archive.pause) test two
  rw [eq] at fee
  have pay := split_reserve hit l r (u.reg (port 0)) (u.reg (port 7)) fee
  refine ⟨t,_,(Routine.seq_runs (port 27) one go).mono le_rfl (by omega),congrArg
    (fun reg => fun i => reg (slot i)) regs |>.trans keep,.inr ⟨by rw [heap];simp,
    i,x,l,r,p,j,hit,a,b,?_⟩⟩
  rw [regs,heap]
  exact ⟨key,val,swapSplit ((swapSplit part).erase (Finmap.mem_of_lookup_eq_some lk)),d,
    lt,rt,by rw [Nat.add_assoc k 1, Nat.add_right_comm];exact Nat.add_le_add_right pay _⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
