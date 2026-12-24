module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Observer
import Mathlib.Tactic

/-! An edit producer starts with the classified queue and stops at the input
to the wire pass. The suffix discharges the remaining return obligations,
including the two argument registers and persistence of the invariant. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

structure StrongRepair (P : Invariant) where
  extra : ℕ
  save : Fin 3 ↪ Fin extra
  observer : Observer P save
  C : ℕ
  code : Bool → Bool → Routine (Start.Probe.TableWidth + extra) 10
  runs : ∀ {D root I K u k h J G side p xs flip f} {s mid : Start.CursorMem},
    StrongReady P D root I K u k h →
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg (Start.cursorArg 0) = .ptr (u p) →
    s.reg (Start.cursorArg 9) = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (Start.cursorArg 1)) flip xs →
    (Start.prepare flip side).Runs s mid (Start.fullRate*(1+xs.length))
      (Start.space*(volume I + xs.length) + f.keys.card) →
    ∀ {out} (job : Start.Work root I J K G u side flip p xs h f s.base out),
    Start.Built job → (P.holds job.x I K ∧ AtGraph D root I K u k h job.x) → Nonempty (Start.Enclosed job mid) →
    ∀ y : Start.Probe.TableMem, y.base.base.base = Start.record mid job.a.pivot →
    Start.Probe.Reading job y →
    ∀ scratch : Fin extra → Word, Remembered h (u p) root (scratch ∘ save) →
    observer.saved job scratch →
    ∃ t u' k' h' w, (code flip side).Runs (y.extend scratch) t w
      (C * (volume I + xs.length) + f.keys.card) ∧
      t.reg (Fin.castAdd extra (Start.editArg 9)) = .ptr root ∧
      Funded P D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg (Fin.castAdd extra (Start.editArg 0))) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ P.pricing.balance I K job.x + C * (1 + xs.length + (I.report J).length)

/-- The producer can use any fixed number of private registers beyond
the two shared banks. Its work may use the fee certificate of the join. -/
structure Producer (P : Invariant) where
  action : Bool → Bool → Repair.Suite
  reserve : ℕ
  save : Fin 3 ↪ Fin (Finish.extra reserve)
  observer : Observer P save
  C : ℕ
  code : Bool → Bool → Code reserve
  runs : ∀ {D root I K u k h J G side p xs flip f} {s mid : Start.CursorMem},
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg (Start.cursorArg 0) = .ptr (u p) →
    s.reg (Start.cursorArg 9) = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (Start.cursorArg 1)) flip xs →
    (Start.prepare flip side).Runs s mid (Start.fullRate*(1+xs.length))
      (Start.space*(volume I + xs.length) + f.keys.card) →
    ∀ {out} (job : Start.Work root I J K G u side flip p xs h f s.base out),
    Start.Built job → (P.holds job.x I K ∧ AtView D root I K u k h job.x p) → Nonempty (Start.Enclosed job mid) →
    ∀ y : Start.Probe.TableMem, y.base.base.base = Start.record mid job.a.pivot →
    Start.Probe.Reading job y →
    ∀ scratch : Fin (Finish.extra reserve) → Word, Remembered h (u p) root (scratch ∘ save) →
    observer.saved job scratch →
    ∃ t n, (code flip side).Runs (y.extend scratch) t n
      (C * (volume I + xs.length) + f.keys.card) ∧
      WireInput P D (P.pricing.balance I K job.x) C n job (bank t) (action flip side)

def rate (A B : ℕ) := max (space A) (time A B + 5)

private theorem budget {A B i j k n m : ℕ} (pos : 1 ≤ m)
    (paid : i+j+n ≤ k+time A B*m) : i+1+(j+4)+n ≤ k+rate A B*m := by
  have le := Nat.mul_le_mul_right m (le_max_right (space A) (time A B+5))
  rw [Nat.add_mul] at le
  unfold rate
  omega

private theorem peak {A B n f : ℕ} :
    max (A*n+f) (space A*n+f) ≤ rate A B*n+f := by
  have cap : space A ≤ rate A B := le_max_left ..
  have le : A ≤ space A := by unfold space;omega
  exact max_le (Nat.add_le_add_right (Nat.mul_le_mul_right n (le.trans cap)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right n cap) _)

def Producer.repair {P : Invariant} (a : Producer P) : StrongRepair P where
  save := a.save
  observer := a.observer
  extra := extra a.reserve
  C := rate a.C (C_back+P.pricing.rate)
  code flip side := .seq (arg a.reserve 19) (a.code flip side) (finish a.reserve flip (a.action flip side))
  runs := by
    intro d root I K u k h J G side p xs flip f s mid ready edit split ptr top dir packet
      run out job built held enc y state table scratch memo seen
    obtain ⟨t,n,go,post⟩ :=
      a.runs edit split ptr top dir packet run job built ⟨held.1,held.2.view p⟩ enc y state table scratch memo seen
    obtain ⟨z,v,k',h',w,last,rootAt,rep,ret,stable,paid⟩ :=
      post.finish ready edit dir go.output_size
    have all := Routine.seq_runs (arg a.reserve 19) go last
    exact ⟨z,v,k',h',_,all.mono le_rfl peak,rootAt,rep,ret,stable,
      budget (by omega) paid⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
