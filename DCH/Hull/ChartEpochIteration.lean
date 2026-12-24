module

public import DCH.Hull.ChartEpochDispatch
import Mathlib.Tactic

/-! Keep the initial flag and loop runs separately so an additional
command can be prefixed without repeating the loop test. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Driver
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog

variable {K : ℕ} {G : Driver K} {s t u v : Memory K 6} {n p k q : ℕ}

def Checked (G : Driver K) (s t : Memory K 6) (n p : ℕ) :=
  ∃v i,(G.flag.code (port 0)).Runs s v 4 s.size ∧ G.loop.Runs v t i p ∧ s.size≤p ∧ 5+i≤n

theorem Checked.runs (proof : G.Checked s t n p) : G.program.Runs s t n p := by
  obtain ⟨_,_,first,last,room,cost⟩ := proof
  exact (Routine.seq_runs (port 0) first last).mono cost (max_le room le_rfl)

theorem Checked.prepend {i r} {cmd : SCall}
    (rest : G.Checked u t n p)
    (first : (G.flag.code (port 0)).Runs s v 4 s.size) (flag : G.Guard v)
    (ptr : v.extra G.cursor=.ptr i) (rd : v.heap.lookup i=some r)
    (kind : decide (r 1=.nil)=Driver.kind cmd) (go : (G.callee cmd).Runs (G.loaded v i r) u k q) :
    G.Checked s t (k+21+n) (max s.size (max q p)) := by
  obtain ⟨w,d,next,loop,room,cost⟩ := rest
  have body_ := Routine.seq_runs (port 0) (G.fetch_runs v ptr rd)
    (Routine.seq_runs (port 0) (G.dispatch_runs flag kind go) next)
  have yes := flag.test
  simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
  have walk := Routine.while_step yes body_ loop
  have in_ := first.output_size
  have low := next.output_size
  exact ⟨v,_,first,walk.mono le_rfl (by omega),le_max_left ..,by omega⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Driver
