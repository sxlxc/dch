module

public import DCH.Unified.Merger.SiteWorklist.Requeue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion

def reopenStepRoutine := seq (embed (pop.toRoutine 33)) (seq query requeue)

variable {base : Rows 10} {x : Site} {s : Memory} {xs ys : List Site}
    {c : ProtectedColoring x.inner.length}

theorem reopenStepRoutine_runs (st : Stacks base (view s) (x::xs) ys)
    (mode : x.cell.closed = true) (width : 2 ≤ x.inner.length)
    (ok : ∀ h, x.Owns h → Compatible x h c)
    (ready : Ready base x c) (available : ∃ i, c.Uncolored i)
    (data : ∀ i, c.Uncolored i → ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
      1 < i → i < x.inner.length → ∃ v : Projection, v.Stored base m.payload) :
    ∃ t work i m kids, reopenStepRoutine.Runs s t work (s.size+room x+2) ∧
      c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Children x i base m kids ∧ Stacks base (view t) (kids++xs) ys ∧
      (∀ k ∈ kids, k.cell.closed = false) ∧
      work+rate*reserve kids ≤ rate*x.phi + rate*(1+physSplitter.C) + projectCost+111 := by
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
  have archive : WorklistRep base ((view v).reg 34) ys g := by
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

end DCH.Unified.Merger.SiteWorklist
