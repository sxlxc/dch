module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeStep
import Mathlib.Tactic

/-! Restore each archive predecessor while normalizing its splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000


def Predecessors (h : Heap) : Word → List ℕ → Prop
  | _, [] => True
  | w, i::is => (∃ r, h.lookup i = some r ∧ r 0 = w) ∧ Predecessors h (.ptr i) is

theorem Predecessors.transfer {is : List ℕ} (b : Predecessors h p is)
    (keep : ∀ i ∈ is, ∀ r, h.lookup i = some r →
      ∃ q, g.lookup i = some q ∧ q 0 = r 0) : Predecessors g p is := by
  induction is generalizing p with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨⟨row,lk,prev⟩,rest⟩ := b
    obtain ⟨_,rd,same⟩ := keep _ List.mem_cons_self _ lk
    exact ⟨⟨_,rd,same.trans prev⟩,ih rest (fun j m => keep j (.tail _ m))⟩

theorem previous (z : SiteData) (p q r : Word) :
    Function.update (siteRow z p q) 0 r = siteRow z r q := by
  funext i
  fin_cases i <;> rfl

def withPrev : Machine := .seq (port 27) (rWrite cursor 0 (port 1)) step

theorem repair (ptr : s.reg cursor = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p q))
    (clean : Clean s.heap z) (reg : Region s.heap f z.ids) :
    ∃ t, (rWrite cursor 0 (port 1)).Runs s t 1 s.size ∧ t.size = s.size ∧ t.reg = s.reg ∧
      Region t.heap f z.ids ∧ Clean t.heap z ∧
        t.heap.lookup z.addr = some (siteRow z (s.reg (port 1)) q) := by
  let t : State := ⟨s.reg,s.heap.insert z.addr (siteRow z (s.reg (port 1)) q)⟩
  have go := rWrite_runs s cursor 0 (port 1) ptr lk
  rw [previous] at go
  have dom : t.heap.keys = s.heap.keys := by
    ext i
    rw [Finmap.mem_keys,Finmap.mem_keys,show t.heap = s.heap.insert _ _ from rfl,Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ Finmap.mem_of_lookup_eq_some lk)
  have tail (i) (mi : i ∈ z.ids.tail) : t.heap.lookup i = s.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ (show i ≠ z.addr from fun e =>
      (List.nodup_cons.mp reg.unique).1 (e ▸ mi))
  refine ⟨t,go,congrArg Finset.card dom,rfl,reg.update dom ?_,
    ⟨⟨_,_,Finmap.lookup_insert _⟩,(tail _ (by simp [SiteData.ids])).trans clean.low,
      (tail _ (by simp [SiteData.ids])).trans clean.high,?_,?_,clean.suspended⟩,Finmap.lookup_insert _⟩
  · intro i m
    exact Finmap.lookup_insert_of_ne _ (show i ≠ z.addr from fun eq =>
      reg.free _ List.mem_cons_self (eq ▸ m))
  · intro l m
    refine (tail _ ?_).trans (clean.lines _ m)
    rcases m with a|b
    · rw [SiteData.ids,show z.lo.line = some l from a];simp
    rw [SiteData.ids,show z.hi.line = some l from b];simp
  intro i row read
  have m := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))
  exact (tail _ (by simp [SiteData.ids,m])).trans (clean.tree i row read)

theorem linkedStep (ptr : s.reg cursor = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p q))
    (clean : Clean s.heap z) (reg : Region s.heap f z.ids) :
    ∃ t y k, withPrev.Runs s t k (s.size + extra z) ∧ Region t.heap f y.ids ∧
      Clean t.heap y ∧ t.heap.lookup y.addr = some (siteRow y (s.reg (port 1)) q) ∧ Change z y ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = .ptr y.addr ∧
      saved t = Function.update (saved s) (arg 9) q ∧
      k + siteReserve y ≤ siteReserve z + fee + 12 := by
  obtain ⟨u,start,sz,same,r,c,rd⟩ := repair ptr lk clean reg
  obtain ⟨t,y,k,go,part,ok,rw_,ch,nil,prev,bank,bill⟩ :=
    step_runs ((congrFun same cursor).trans ptr) rd c r
  refine ⟨t,y,_,(Routine.seq_runs (port 27) start go).mono le_rfl (by omega),part,ok,
    rw_,ch,nil,by rw [ch.addr];exact prev,?_,by omega⟩
  exact bank.trans (by rw [show saved u = saved s from funext (fun i => congrFun same (slot i))])

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
