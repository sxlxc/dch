module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactEvent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact
variable {a b : State} {east : Bool} {q : Exact.Query}

def target (east : Bool) (i : Fin 32) :=
  if east then Banks.right (R_tp+R_tp) R_tp (high i) else middle (high i)

def fetch (east : Bool) (i j : Fin 32) : TripleCode :=
  rCopy (target east i) (primary (port j))

theorem fetch_runs (s a b : State) (east : Bool) (i j : Fin 32) :
    (fetch east i j).Runs (held s a b)
      (held (s.put (port j) (bankRegs (if east then b else a) i)) a b) 1 s.size := by
  have rec_ : (held s a b).reg (target east i) = bankRegs (if east then b else a) i := by
    cases east
    · exact (Banks.left_reg (s.extend a.reg).reg b.reg s.heap _).trans (Banks.right_reg ..)
    exact Banks.right_reg (s.extend a.reg).reg b.reg s.heap _
  have cp := rCopy_runs (held s a b) (target east i) (primary (port j))
  rw [rec_,held.put] at cp
  exact cp

def fetchQuery (east : Bool) : TripleCode :=
  .seq (primary (port 27)) (fetch east (if east then 6 else 7) 16)
  (.seq (primary (port 27)) (fetch east (if east then 7 else 6) 17)
  (.seq (primary (port 27)) (fetch east (if east then 8 else 9) 18)
    (fetch east (if east then 9 else 8) 19)))

theorem fetchQuery_runs (s : State) (bank : At (if east then b else a) (directed east q)) :
    ∃ v, (fetchQuery east).Runs (held s a b) (held v a b) 7 s.size ∧
      portData v q ∧ v.heap = s.heap ∧ saved v = saved s := by
  have ports : bankRegs (if east then b else a) (if east then 6 else 7) = .ptr q.a.cache ∧
      bankRegs (if east then b else a) (if east then 7 else 6) = .ptr q.b.cache ∧
      bankRegs (if east then b else a) (if east then 8 else 9) = .ptr q.c.cache ∧
      bankRegs (if east then b else a) (if east then 9 else 8) = .ptr q.d.cache := by
    cases east
    · obtain ⟨⟨i,j,k,l⟩,_⟩ := bank;exact ⟨j,i,l,k⟩
    exact bank.1
  obtain ⟨i,j,k,l⟩ := ports
  let m := s.put (port 16) (.ptr q.a.cache)
  let n := m.put (port 17) (.ptr q.b.cache)
  let p := n.put (port 18) (.ptr q.c.cache)
  let v := p.put (port 19) (.ptr q.d.cache)
  have one := fetch_runs s a b east (if east then 6 else 7) 16
  have two := fetch_runs m a b east (if east then 7 else 6) 17
  have three := fetch_runs n a b east (if east then 8 else 9) 18
  have four := fetch_runs p a b east (if east then 9 else 8) 19
  rw [i] at one
  rw [j] at two
  rw [k] at three
  rw [l] at four
  refine ⟨v,(Routine.seq_runs _ one (Routine.seq_runs _ two (Routine.seq_runs _ three four))).mono
    le_rfl (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),?_,rfl,?_⟩
  · simp (disch := apply Fusion.ports;decide) [portData,v,p,n,m,Store.put]
  funext w;simp [Fusion.reg_saved,v,p,n,m,Store.put,apart]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
