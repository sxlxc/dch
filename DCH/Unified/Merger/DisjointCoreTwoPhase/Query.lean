module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Close
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical
open Shadow (lineWord)

def queryRoutine (closed : Bool) : Machine :=
  .seq (port 27) (closeIfOpen closed)
    (.seq (port 27) loadLines (probe.bank R_core))

def probeFee := (MergerReplace.allowance (61 + rate_sp * fastSplitter.C + I_walk)).val

private theorem charge {r p q n k c i a b : ℕ}
    (fee : k + r*q ≤ r*(p+c)) (le : p ≤ a) (room : 61 + r*c + i ≤ b) :
    42+1+(17+1+k) + r*q + i*(n+1) ≤ r*a + i*n + b := by
  have h := Nat.mul_le_mul_left r le
  rw [Nat.mul_add] at fee
  rw [Nat.mul_succ]
  omega

variable {s : State} {f : Heap} {z : SiteData} {c : ProtectedColoring z.entries.length}

/-- Query a pending header, including open children which need not occur
in a resident archive. Scratch registers cannot overwrite the saved header. -/
theorem queryRoutine_runs (cur : saved s anchor = .ptr z.addr)
    (rep : atTree s z c) (sp : Split s.heap z.storage f)
    (rows : Headers f z)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost f
      (lineWord (facingLine z.lo)) (lineWord (facingLine z.hi)) z.entries c) :
    ∃ t q k, (queryRoutine z.closed).Runs s t k
      (s.size+1+fastSplitter.C*(1+z.entries.length)) ∧
      saved t = saved s ∧ SplitterFast.Reply fastSplitter.closed z.entries c (color t) f q ∧
      k + rate_sp*q + I_walk*(z.inner.length+1) ≤ siteReserve z + probeFee := by
  obtain ⟨u,p,g,old,one,save,part,le,tree,shrink⟩ := closeIfOpen_runs rep sp
  have headers : Headers u.heap z := by
    obtain ⟨a,b,l,r,w,i,j,head,lo,hi⟩ := rows
    rw [part.eq]
    exact ⟨a,b,l,r,w,i,j,TieBookWrapper.rightRead part.sep head,
      TieBookWrapper.rightRead part.sep lo,TieBookWrapper.rightRead part.sep hi⟩
  obtain ⟨v,two,heap,keep,handle,left,right⟩ :=
    loadLines_runs (save.symm ▸ cur) headers
  rw [← left,← right] at oracle
  rw [← handle] at tree
  obtain ⟨out,q,k,run,reply,paid⟩ := fastSplitter.query_runs (color v) _ old c p g f
    shadowOracle coreOracleCost tree (heap.trans part.eq) part.sep shrink oracle
  obtain ⟨t,call,res,bank⟩ := color_runs run
  have bound : f.keys.card ≤ s.size := by
    change _ ≤ s.heap.keys.card
    rw [sp.size];omega
  have sz := one.output_size
  have cost : k + rate_sp*q ≤ rate_sp*(p+fastSplitter.C) := paid
  refine ⟨t,q,_,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two call)).mono
    le_rfl (by omega),bank.trans (keep.trans save),by rw [res];exact reply,?_⟩
  exact charge cost le (MergerReplace.allowance _).property

def takeSite (z : SiteData) (i : ℕ) (h : Heap) (p : ℕ) (root : Word) : SiteData :=
  {z with
    inner := z.inner.take i, keys := z.keys.take i, storage := h,
    handle := root, splitterPhi := p, closed := false}

def dropSite (z : SiteData) (i : ℕ) (h : Heap) (p : ℕ) (root : Word) : SiteData :=
  {z with
    inner := z.inner.drop (i-1), keys := z.keys.drop (i-1), storage := h,
    handle := root, splitterPhi := p, closed := false}

theorem split_reserve {i p q k : ℕ} (hit : c.Uncolored i) (h g : Heap) (a b : Word)
    (fee : k + rate_sp*(p+q) + I_walk*(z.inner.length+1) ≤ siteReserve z + probeFee) :
    k + archiveReserve [takeSite z i h p a,dropSite z i g q b] ≤ siteReserve z + probeFee := by
  obtain ⟨lo,hi⟩ := hit.real
  simp only [SiteData.entries,List.length_zip,List.length_map] at hi
  have len : min i z.inner.length + (z.inner.length - (i-1)) = z.inner.length+1 := by omega
  rw [← len,Nat.mul_add rate_sp,Nat.mul_add I_walk] at fee
  simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    siteReserve,takeSite,dropSite,List.length_take,List.length_drop] at *
  omega

theorem pause_reserve {k p : ℕ} (h : Heap) (root : Word)
    (fee : k + rate_sp*p + I_walk*(z.inner.length+1) ≤ siteReserve z + probeFee) :
    k + archiveReserve [{z.install root p h with closed := true}] ≤ siteReserve z + probeFee := by
  change k + (rate_sp*p + I_walk*z.inner.length + 0) ≤ _
  rw [Nat.mul_succ] at fee
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
