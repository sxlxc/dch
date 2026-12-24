module

public import DCH.Merger.Machine.ScanPivotDynamicBirth
import Mathlib.Tactic

/-! Execute the creation, exchange, and entire later recorded subtree of a joined descriptor on the same physical packet and two wing trees. All work depends only on the injected packet, the old digit accounts, and the recorded splitter work. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S}
  {p q : PointCertificate S T G} {read : ℝ → SiteInput S} {s : GapState read p q}
  {sep : p.right.1<q.left.1} {full : Slice (SiteInput S)} {rows : SliceRows p.origin q.origin full}
  {frame : CandidateFrame tab p.origin q.origin full} {keys : s.keys=full.items.map (fun u => u.p.1)}
  {j : SplitterJoin.Closed s.keys} {z : Joined Ptr}
local notation "cell_" => HeldCell.joined p q read s sep full rows frame keys
local notation "st_" => Archived.saved (HeldCell.active cell_)

variable {U : Finset Point} {w : EdgeWindows S U} {events : List (PhaseEvent S T G)}
  {bands : List (StoredBand S T G)} {m : ℕ}

private theorem remaining {t : Tape Ptr} {test : Ptr → Bool × Bool}
    {h : ProbeTree.Junction.Input Ptr} {a b k : ℕ} {y : Joined Ptr}
    (run : Special z t test h a b (.pause y) k) : y.fresh.length≤z.fresh.length := by
  cases run with
  | pause => simp [transfer]

def pointer (z : Joined Ptr) (xs : List ℕ) (ticket : SearchToken) : Ordinary.Descriptor :=
  .joined z (header z).1 (mount xs z.start z.stop true ticket)

theorem pipeline (win : Window heap loc full xs) (seq : z.rows=xs.map Ptr.cell)
    (l : z.start=j.blocks.left.size) (r : z.stop=j.stop)
    (a : JoinQuery j p q read) (said : a.answer=.pause s.splitter)
    {log : RecordedEvents w (.selected p) (.selected q) (st_) events}
    (bill : log.Output bands m) :
    ∃y book k t u,
      Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input j.blocks.left.size j.stop (.pause y) k ∧
      y.rows=xs.map Ptr.cell ∧
      Ordinary.Visit heap loc w log xs (pointer y xs (numericToken (st_))) (opening (st_) y.start y.stop true+y.saved) book t u ∧
      Ordinary.Archive heap loc bands book u ∧
      (header z).2+k+(header y).2+t+u ≤ Dynamic.bank z.left+Dynamic.bank z.right+
        158*z.fresh.length+99+20068*m := by
  obtain ⟨later,y,k,mode,run,rows_,left,right,price⟩ :=
    suspended_stage (rows:=rows) (frame:=frame) (keys:=keys) (sep:=sep) win seq l r a said
  have active : Deferred (st_) y.start y.stop := by
    rw [left,right]
    exact (gap s sep rows frame keys later mode).1
  have held : Ordinary.Ready heap xs (st_) (pointer y xs (numericToken (st_)))
      (opening (st_) y.start y.stop true+y.saved) :=
    .joined (header_ok rows_) (mount_join rows_ rfl rfl active)
  obtain ⟨book,t,u,visit,archive,cost⟩ := Ordinary.traverse win held bill
  refine ⟨_,_,_,_,_,run,rows_,visit,archive,?_⟩
  have := remaining run
  simp only [opening,↓reduceIte,Joined.stop] at cost
  rw [header,header]
  rw [show z.saved=Dynamic.bank z.left+Dynamic.bank z.right+92*z.fresh.length from rfl] at price
  dsimp only
  omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
