module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Dock
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Observer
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
namespace Observer
open Start.Probe (TableWidth TableMem)
open RegisterMap (store words inside outside)
open TwoPhaseEngine.FrontWire (Source Load fill fill_runs)
variable {R T M n k : ℕ} {s : Store T 10} {a b : Fin R → Word}
  {spec : Fin M → Source T} {inputs out : Fin M → Word}

def left (T R : ℕ) := Fin.castAddEmb R (n:=T)
def right (T : ℕ) (e : Fin M ↪ Fin R) := e.trans (Banks.right T R)

theorem apart (T : ℕ) (e : Fin M ↪ Fin R) (i : Fin T) (j : Fin M) :
    left T R i ≠ right T e j := by
  intro eq
  have h : i.val = T+(e j).val := congrArg Fin.val eq
  omega

def positions (T : ℕ) (e : Fin M ↪ Fin R) := Dock.pair _ _ (apart T e)

theorem merge (s : Store T 10) (e : Fin M ↪ Fin R) (a : Fin R → Word)
    (out : Fin M → Word) :
    store (positions T e) (s.extend a).reg (s.extend out) =
      s.extend (words e a out) := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun u => ?_) (fun v => ?_) i
  · have l : positions T e (Fin.castAdd M u) = Fin.castAdd R u := by
      simp [positions,Dock.pair,left]
    rw [←l]
    exact (RegisterMap.inside ..).trans (by rw [l];simp [Store.extend])
  by_cases m : ∃ j, e j = v
  · obtain ⟨j,rfl⟩ := m
    have r : positions T e (Fin.natAdd T j) = Fin.natAdd T (e j) := by
      simp [positions,Dock.pair,right]; rfl
    rw [←r]
    exact (RegisterMap.inside ..).trans (by rw [r];simp [Store.extend,RegisterMap.inside])
  have off : ∀ j, e j ≠ v := fun j h => m ⟨j,h⟩
  have ne : ∀ j, positions T e j ≠ Fin.natAdd T v := by
    intro j
    refine Fin.addCases (fun w => ?_) (fun w => ?_) j <;>
      simp [positions,Dock.pair,right,left]
    · intro bad
      have eq : w.val = T+v.val := congrArg Fin.val bad
      omega
    exact fun bad => off w ((Banks.right T R).injective bad)
  exact (outside _ _ _ ne).trans (by simp [Store.extend,outside _ _ _ off])

def prepare (e : Fin M ↪ Fin R) (spec : Fin M → Source T)
    (guard : Fin T) (f : Routine M 10) : Routine (T+R) 10 :=
  RegisterMap.program (Routine.seq (Fin.castAdd M guard) (fill spec)
    (RegisterMap.program f (Banks.right T M))) (positions T e)

theorem prepare_runs (e : Fin M ↪ Fin R) (guard : Fin T)
    (ok : Load s spec inputs) {f : Routine M 10}
    (go : f.Runs ⟨inputs,s.heap⟩ ⟨out,s.heap⟩ n s.size) (a : Fin R → Word) :
    (prepare e spec guard f).Runs (s.extend a) (s.extend (words e a out)) (2*M+1+n) s.size := by
  have start := fill_runs ok (a ∘ e)
  have last := Banks.right_runs (a:=s.reg) (b:=inputs) (h:=s.heap) go
  have full := (Routine.seq_runs (Fin.castAdd M guard) start last).mono le_rfl (max_le le_rfl le_rfl)
  have run := RegisterMap.runs _ (positions T e) (s.extend a).reg full
  change (prepare e spec guard f).Runs
    (store (positions T e) (s.extend a).reg (s.extend (a ∘ e)))
    (store (positions T e) (s.extend a).reg (s.extend out)) (2*M+1+n) s.size at run
  have same : words e a (a ∘ e) = a := by
    funext j
    by_cases eq : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := eq
      exact RegisterMap.inside ..
    exact outside _ _ _ (fun i h => eq ⟨i,h⟩)
  rwa [merge,merge,same] at run

end Observer

end DCH.Unified.Merger.PhysMergerFinal.Finish
