module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Inversion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch

/-- The same shadow query as a suspended probe. The split continuation
transfers the old endpoints and releases the detached parent header. -/
def reopenProbe : Machine := probeBranch true

structure ReopenInput (s : State) (z : SiteData) (p q l r w : Word)
    (c : ProtectedColoring z.entries.length) (f : Heap) (n : ℕ) : Prop where
  closed : z.closed = true
  inverted : z.lo.kind = .inverted ∨ z.hi.kind = .inverted
  probe : ProbeInput s z p q l r w c f n
  free : ∃ i, c.Uncolored i

variable {s t : State} {z : SiteData} {p q l r w : Word}
    {c : ProtectedColoring z.entries.length} {f : Heap} {n : ℕ}

theorem reopenRoutine_runs (pos : (low s).reg 0 = .ptr z.addr)
    (data : ReopenInput s z p q l r w c f n) :
    ∃ t v k x y, reopenProbe.Runs s t (k+10)
      (s.size+6+fastSplitter.C*(1+z.entries.length)) ∧
      saved t = saved s ∧ t.heap = v.heap ∧ Answer s v z c f l r n k [x,y] ∧
      (low t).reg 0 = .ptr x.addr ∧ field t.heap x.addr 9 = .ptr y.addr ∧
      field t.heap y.addr 9 = w ∧ sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = n ∧
      x.lo = z.lo ∧ y.hi = z.hi ∧ x.closed = false ∧ y.closed = false ∧
      k + archiveReserve [x,y] ≤ siteReserve z + probeFee + 119 := by
  obtain ⟨t,v,k,sites,run,save,h,ans,shape,cost⟩ := probeBranch_runs pos data.probe
  rw [data.closed] at run
  have split : ∃ x y, sites = [x,y] ∧ x.lo = z.lo ∧ y.hi = z.hi ∧
      x.closed = false ∧ y.closed = false := by
    rcases ans with ⟨all,_⟩|⟨u,i,a,b,d,j,m,x,y,eq,_,_,_,_,_,_,_,_,_,ch,_⟩
    · obtain ⟨i,free⟩ := data.free
      exact (all i free).elim
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := ch.created
    exact ⟨_,_,eq,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,y,rfl,lo,hi,op,op'⟩ := split
  rcases shape with ⟨bad,_⟩|⟨a,b,eq,ptr,link,tail,len⟩
  · cases bad
  cases eq
  exact ⟨t,v,k,x,y,run,save,h,ans,ptr,link,tail,len,lo,hi,op,op',cost⟩

theorem inverted_dispatch (inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted) :
    (z.closed = true → action z = .reopen) ∧
    (z.closed = false → ∃ back, action z = .walk back ∧
      (boundary z back).kind = .inverted) := by
  by_cases left : z.lo.kind = .inverted
  · exact ⟨fun cl => by simp [action,choose,left,cl],
      fun cl => ⟨false,by simp [action,choose,left,cl],left⟩⟩
  have ne : z.lo.kind.code ≠ Kind.inverted.code := by
    cases e : z.lo.kind <;> norm_num [Kind.code]; contradiction
  have right := inv.resolve_left left
  exact ⟨fun cl => by simp [action,choose,ne,right,cl],
    fun cl => ⟨true,by simp [action,choose,ne,right,cl],right⟩⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
