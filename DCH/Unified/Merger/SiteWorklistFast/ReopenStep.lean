module
public import DCH.Unified.Merger.SiteWorklistFast.Requeue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

namespace Inversion

def reopenStepRoutine := seq (embed (pop.toRoutine 33)) (seq query requeue)

variable {base : Rows 10} {x : Site} {s : Memory} {xs ys : List Site}
    {c : ProtectedColoring x.inner.length}

theorem reopenStepRoutine_runs (st : Stacks base (view s) (x::xs) ys)
    (mode : x.cell.closed = true) (width : 2 ≤ x.inner.length)
    (ok : ∀ h, Owns x h → Compatible x h c)
    (ready : Ready base x c) (available : ∃ i, c.Uncolored i)
    (data : ∀ i, c.Uncolored i → ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
      1 < i → i < x.inner.length → ∃ v : Projection, v.Stored base m.payload) :
    ∃ t work i m kids, reopenStepRoutine.Runs s t work (s.size+room x+2) ∧
      c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Children x i base m kids ∧ Stacks base (view t) (kids++xs) ys ∧
      (∀ k ∈ kids, k.cell.closed = false) ∧
      work+rate*reserve kids ≤ rate*x.phi + rate*(1+fastSplitter.C) + projectCost+111 := by
  obtain ⟨nil,g,out,rep⟩ := st
  obtain ⟨u,a,f,popRun,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
  obtain ⟨b,start,eb⟩ := embed_runs (s:=s) popRun
  subst u
  have inc : Seed.Contains base f := fun j r lk => tail.includes _ _ (out.includes j r lk)
  obtain ⟨v,z,w,go,reply,keep,fee⟩ := query_runs (s:=b) ld (n.trans nil) (ok _ one)
    h d (ready.mono inc)
  obtain ⟨i,m,hit,idx,split⟩ := forced_split reply available
  have ctx := (Context.of_loaded ld (n.trans nil)).keep keep
  rw [ld.next] at tail
  have archive : FastWorklistRep base ((view v).reg 34) ys g := by
    rw [keep 34 (by decide),o];exact out
  obtain ⟨t,kids,last,rel,post,le⟩ := requeue_runs ctx archive tail split width
    hit.real.1 hit.real.2 (data i hit m idx)
  have sz₀ : (view s).size = s.size := rfl
  have sz₁ : f.keys.card ≤ s.size := by
    rw [sz₀,show (view b).size = (view b).heap.keys.card from rfl,h,rows_union_card d] at sz
    omega
  have := go.output_size
  refine ⟨t,_,i,m,kids,(Routine.seq_runs (bank 33) start (Routine.seq_runs (bank 33) go last)).mono
    le_rfl (by omega),hit,idx,rel,post,?_,?_⟩
  · cases rel <;> simp [survivor,childL,childR]
  have := Nat.mul_le_mul_left rate le
  simp only [price,opening,mode,ite_true,Nat.zero_add] at fee
  omega

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
