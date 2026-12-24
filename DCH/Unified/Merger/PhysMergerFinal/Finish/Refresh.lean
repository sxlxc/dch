module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Complete
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Sweep
import Mathlib.Tactic

/-! Run the queue pass directly on the classified input bank and bound its peak in terms of the original input volume. -/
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

abbrev capacity (N : ℕ) := Start.Launch.StageWidth + N
def refreshPorts (N : ℕ) : Fin Start.Launch.StageWidth ↪ Fin (width (capacity N)) :=
  ⟨Fin.castLE (by unfold width extra capacity;omega),fun _ _ h => by have e := congrArg Fin.val h;exact Fin.ext e⟩

def stage {N : ℕ} (s : State (capacity N)) := RegisterMap.gather (refreshPorts N) s

theorem stage_table {N : ℕ} (y : Start.Probe.TableMem)
    (scratch : Fin (extra (capacity N)) → Word) :
    Start.Launch.table (stage (y.extend scratch)).base = y := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change (y.extend scratch).reg (Fin.castAdd (extra (capacity N)) i) = y.reg i
  exact Banks.left_reg ..

def cap (C : ℕ) := C + Start.space + 1201

private theorem total {a c i l j m f : ℕ} (pos : 1 ≤ i)
    (head : j ≤ a*(i+l)+f) (le : m ≤ 8*i) :
    j+1+24*(4*m+18) ≤ (c+a+1201)*(i+l)+f := by
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem refresh_peak (job : Start.Work root I J K G u b flip p xs h f src out)
    (room : mid.size ≤ Start.space * (volume I + xs.length) + f.keys.card) (C : ℕ) :
    mid.size+1+24*Start.Launch.workspace job ≤ cap C*(volume I + xs.length) + f.keys.card := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  have len := slab.logical.size
  rw [Data.all,List.length_append] at len
  apply total (by unfold volume;omega) room
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

def runRefresh (N : ℕ) (b : Bool) : Code (capacity N) :=
  RegisterMap.program (Start.Launch.refresh b) (refreshPorts N)

def After (a : Start.Enclosed job mid) {N : ℕ} (s : State (capacity N))
    (ys : List SiteData) (k : ℕ) :=
  Refreshed a (stage s).base (stage s).extra ys k

theorem runRefresh_runs (a : Start.Enclosed job mid)
    (room : mid.size ≤ Start.space * (volume I + xs.length) + f.keys.card)
    (y : Start.Probe.TableMem) (before : y.base.base.base = Start.record mid job.a.pivot)
    (read : Start.Probe.Reading job y) (C N : ℕ) (scratch : Fin (extra (capacity N)) → Word) :
    ∃ t ys k, (runRefresh N b).Runs (y.extend scratch) t k
      (cap C * (volume I + xs.length) + f.keys.card) ∧ After a t ys k := by
  let s := y.extend scratch
  have eq : Start.Launch.table (stage s).base = y := stage_table y scratch
  obtain ⟨r,v,k,ys,run,done⟩ := Start.Launch.refresh_runs a (stage s).base
    (by rw [eq];exact before) (by rw [eq];exact read) (stage s).extra
  rw [Store.extend_base] at run
  have go := RegisterMap.runs _ (refreshPorts N) s.reg run
  rw [stage,RegisterMap.store_gather] at go
  refine ⟨_,ys,k,go.mono le_rfl (refresh_peak job room C),?_⟩
  rw [After,stage,RegisterMap.gather_store,Store.base_extend,
    show (r.extend v).extra = v from funext fun _ => Banks.right_reg ..]
  exact done

end DCH.Unified.Merger.PhysMergerFinal.Finish
