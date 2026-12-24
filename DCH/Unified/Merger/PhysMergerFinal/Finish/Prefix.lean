module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Refresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Conditions
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Runner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start.Refinement (Slots RunMem First maximum runner runner_runs)
open TwoPhaseEngine (itemRate)
abbrev room (N : ℕ) := Slots + N
def entryMap (N : ℕ) : Fin Slots ↪ Fin (width (room N)) :=
  ⟨Fin.castLE (by unfold width extra room;omega),fun _ _ h => by have e := congrArg Fin.val h;exact Fin.ext e⟩

def middle {N : ℕ} (s : State (room N)) := RegisterMap.gather (entryMap N) s

theorem middle_table {N : ℕ} (y : Start.Probe.TableMem)
    (scratch : Fin (extra (room N)) → Word) :
    Start.Launch.table (middle (y.extend scratch)).base.base.base.base = y := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change (y.extend scratch).reg (Fin.castAdd (extra (room N)) i) = y.reg i
  exact Banks.left_reg ..

def peak (C : ℕ) := cap C + 24 * itemRate + 192

private theorem total {a c n k m : ℕ} (pos : 1 ≤ n) (room : m ≤ a*n+k) :
    m + c*n + 24*8 ≤ (a+c+192)*n + k := by
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem prefix_peak (job : Start.Work root I J K G u b flip p xs h f src out)
    (size : mid.size ≤ Start.space * (volume I + xs.length) + f.keys.card) (C : ℕ) :
    maximum mid job + 24*itemRate*(volume I + xs.length) + 24*8 ≤
      peak C*(volume I + xs.length) + f.keys.card :=
  total (by unfold volume;omega) (refresh_peak job size C)

def prefixCode (N : ℕ) (b : Bool) : Code (room N) :=
  RegisterMap.program (runner b) (entryMap N)

def vault (N : ℕ) : Fin N ↪ Fin (extra (room N)) :=
  (Banks.right Slots N).trans (Banks.right WireToBack.WireToBackWidth _)

def shelf (N : ℕ) : Fin N ↪ Fin (width (room N)) :=
  (vault N).trans (Banks.right Start.Probe.TableWidth _)

theorem prefix_runs (a : Start.Enclosed job mid)
    (size : mid.size ≤ Start.space * (volume I + xs.length) + f.keys.card)
    (edit : PerturbedEdit I K b p xs J G flip) (c : Start.Refinement.Conditions job)
    (y : Start.Probe.TableMem) (before : y.base.base.base = Start.record mid job.a.pivot)
    (read : Start.Probe.Reading job y) (C N : ℕ) (scratch : Fin (extra (room N)) → Word) :
    ∃ t k, (prefixCode N b).Runs (y.extend scratch) t k
      (peak C * (volume I + xs.length) + f.keys.card) ∧
      (∀ i, t.reg (shelf N i) = scratch (vault N i)) ∧
      ∀ᶠ τ in levels, Nonempty (First a (middle t) k τ) := by
  let s := y.extend scratch
  have eq : Start.Launch.table (middle s).base.base.base.base = y := middle_table y scratch
  obtain ⟨n,target,run,done⟩ := runner_runs a (middle s)
    (by rw [eq];exact before) (by rw [eq];exact read) edit c (prefix_peak job size C)
  have go := RegisterMap.runs _ (entryMap N) s.reg run
  rw [middle,RegisterMap.store_gather] at go
  refine ⟨_,n,go,?_,by rw [middle,RegisterMap.gather_store];exact done⟩
  intro i
  have ne (j : Fin Slots) : entryMap N j ≠ shelf N i := by
    intro e
    have bad := congrArg Fin.val e
    change j.val = Start.Probe.TableWidth + (WireToBack.WireToBackWidth + (Slots + i.val)) at bad
    omega
  exact (RegisterMap.outside _ _ _ ne).trans (Banks.right_reg ..)

end DCH.Unified.Merger.PhysMergerFinal.Finish
