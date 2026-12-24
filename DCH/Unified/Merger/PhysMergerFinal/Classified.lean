module
public import DCH.Unified.Merger.PhysMergerFinal.Inspect
public import DCH.Unified.Merger.PhysMergerFinal.SingletonDecides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume)
open Probe (TableMem TableWidth Count)

def editArg (i : Fin 140) := Fin.castAdd Count (Fin.castAdd R_tp (Fin.castAdd 1 (recallArg i)))
def initialState (s : TableMem) : CursorMem := s.base.base.base.base.base

theorem editRoom : R_core ≤ TableWidth :=
  recallRoom.trans (by unfold TableWidth Probe.Width CopyWidth;omega)

def beginEdit (flip b : Bool) : Routine TableWidth 10 :=
  .seq (editArg 19) ((((capture flip b).bank 1).bank R_tp).bank Count) (Probe.inspect b)

def editPrice (a c : ℕ) := a + 1 + c
abbrev editRate := editPrice captureRate (Probe.completeRate Probe.rate)
def roomForOne (n : ℕ) := n + 1
abbrev editSpace := roomForOne space

private theorem bill (a c n : ℕ) :
    a*(1+n)+1+c*(1+n) ≤ editPrice a c*(1+n) := by
  unfold editPrice
  rw [Nat.add_mul,Nat.add_mul]
  omega

private theorem cap {n k a caller : ℕ} (pos : 1 ≤ n) (small : k ≤ a*n + caller) :
    max (a*n + caller) (k+1) ≤ roomForOne a*n + caller := by
  unfold roomForOne
  rw [Nat.add_mul,one_mul]
  omega

set_option maxRecDepth 4096 in
/-- A single finite routine. Its persistent output consists of the
prepared heap, four original pivot fields and a pair of flags per site.
The temporary allocation used for historical crossings is released. -/
theorem beginEdit_runs {D : Directory} {s : TableMem} {k : ℕ}
    (rep : Ready D root I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (editArg 0) = .ptr (u p))
    (top : s.reg (editArg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (editArg 1)) flip xs) :
    let work := editRate*(1+xs.length)
    let peak := editSpace*(volume I + xs.length) + f.keys.card
    ∃ (y : TableMem) (mid : CursorMem) (out : Memory)
      (job : Work root I J K G u b flip p xs h f (initialState s).base out),
      (beginEdit flip b).Runs s y work peak ∧ SweepAudit (beginEdit flip b) s y work peak ∧
      (prepare flip b).Runs (initialState s) mid (fullRate*(1+xs.length))
        (space*(volume I + xs.length) + f.keys.card) ∧
      Nonempty (Enclosed job mid) ∧ y.base.base.base = record mid job.a.pivot ∧
      Probe.Reading job y := by
  intro work peak
  let start : RecallMem := s.base.base.base
  obtain ⟨mid,out,job,pre,_,go,⟨enc⟩⟩ :=
    capture_runs (s:=start.base.base) start.base.extra start.extra rep edit sp ptr top dir pkt
  rw [Store.extend_base,Store.extend_base] at pre
  obtain ⟨y,check,_,kept,read⟩ := Probe.inspect_runs enc s.base.base.extra s.base.extra s.extra
  have lifted := (((capture flip b).bank 1).bank R_tp).bank_runs s.extra
    (((capture flip b).bank 1).bank_runs s.base.extra ((capture flip b).bank_runs s.base.base.extra pre))
  unfold start at lifted
  rw [Store.extend_base,Store.extend_base,Store.extend_base] at lifted
  have total : (beginEdit flip b).Runs s y work peak :=
    (Routine.seq_runs (editArg 19) lifted check).mono (bill ..)
      (cap (by unfold volume;omega) go.output_size)
  exact ⟨_,_,_,job,total,sweep_audit total,go,⟨enc⟩,kept,read⟩

theorem Probe.Reading.singleton {p : Point}
    {w : Work root (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out}
    {y : TableMem} (table : Probe.Reading w y) :
    ∃ i : Fin 24, ∃ z ∈ stream false w.hist, w.sites[i.val]? = some z ∧
      z.lo.kind = .equality ∧ FindCrossing.Incident z w.a.pivot.cache ∧
      y.extra (Probe.pos false i) = .nil := by
  obtain ⟨z,mem,kind,hit⟩ := w.singleton_incident
  obtain ⟨i,slot,flag⟩ := table z mem
  exact ⟨i,z,mem,slot,kind,hit,w.singleton_nil mem hit kind (flag false)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
