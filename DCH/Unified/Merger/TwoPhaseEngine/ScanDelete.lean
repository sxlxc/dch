module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanTransfer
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
def held (s a b : State) : Triple := (s.extend a.reg).extend b.reg

def cutPort (back : Bool) :=
  if back then middle (high 6) else Banks.right (R_tp+R_tp) R_tp (high 6)

def deleteSide (back : Bool) : TripleCode :=
  .seq (primary (port 27)) (rCopy (cutPort back) (primary (slot (arg 7))))
    (((trimRoutine back).bank R_tp).bank R_tp)

def stashHead (s : State) := s.put (slot (arg 5)) (s.reg (port 0))

def deleteBoth : TripleCode :=
  .seq (primary (port 27)) (rCopy (primary (port 0)) (primary (slot (arg 5)))) (
  .seq (primary (port 27)) (deleteSide true) (.seq (primary (port 27))
    (rCopy (primary (slot (arg 8))) (primary (port 0))) (deleteSide false)))

variable {a b : State} {back : Bool} {sl : OracleArray.Slice (SiteInput S)}

theorem put_left {m n : ℕ} (z : Store m 10) (d : Fin n → Word) (p : Fin m) (v : Word) :
    (z.extend d).put (Fin.castAdd n p) v = (z.put p v).extend d := by
  suffices eq : ((z.extend d).put (Fin.castAdd n p) v).reg = ((z.put p v).extend d).reg by
    exact congrArg (fun reg => (⟨reg,z.heap⟩ : Store (m+n) 10)) eq
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases h : j = p
    · subst j;simp [Store.put,Store.extend]
    simp [Store.put,Store.extend,h]
  have ne : Fin.natAdd m j ≠ Fin.castAdd n p := by
    intro e
    have val := congrArg Fin.val e
    change m + j.val = p.val at val
    omega
  simp [Store.put,Store.extend,ne]

theorem held.put (s a b : State) (p : Fin R_tp) (v : Word) :
    (held s a b).put (primary p) v = held (s.put p v) a b := by
  rw [held,primary,put_left,put_left];rfl

theorem held.get (s a b : State) (back : Bool) :
    (held s a b).reg (cutPort back) = bankRegs (if back then a else b) 6 := by
  cases back
  · exact Banks.right_reg (s.extend a.reg).reg b.reg s.heap _
  exact (Banks.left_reg (s.extend a.reg).reg b.reg s.heap _).trans (Banks.right_reg ..)

def aimCut (s a b : State) (back : Bool) :=
  s.put (slot (arg 7)) (bankRegs (if back then a else b) 6)

theorem deleteSide_runs (pre : PairFrame s.heap l r)
    (align : Aligned l.site back (if back then a else b) τ sl)
    (cur : s.reg (port 0) = .ptr l.site.addr) :
    ∃ t k d, (deleteSide back).Runs (held s a b) (held t a b) (2+k) s.size ∧
      Walked (aimCut s a b back) t l d τ sl k ∧ PairFrame t.heap d r := by
  have pos : (aimCut s a b back).reg (port 0) = .ptr l.site.addr := by
    simp only [aimCut,Store.put,Function.update_of_ne (apart (arg 7) 0).symm,cur]
  obtain ⟨t,k,d,go,moved,out⟩ := PairFrame.walk (s:=aimCut s a b back) pre align
    (Function.update_self ..) pos
  have cp := rCopy_runs (held s a b) (cutPort back) (primary (slot (arg 7)))
  rw [held.get,held.put] at cp
  have run := Routine.seq_runs (primary (port 27)) cp
    (((trimRoutine back).bank R_tp).bank_runs b.reg ((trimRoutine back).bank_runs a.reg go))
  exact ⟨_,_,_,run.mono le_rfl (max_le le_rfl le_rfl),moved,out⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
