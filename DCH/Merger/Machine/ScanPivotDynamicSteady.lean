module

public import DCH.Merger.Machine.ScanPivotDynamicToken
import Mathlib.Tactic

/-! The fixed tape is determined by its ordered point labels. The frames before and after a source edit agree even when the other input, shortcut set and archive indices all change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open Exchange BridgeCode.Capture
variable {table : CandidateTable S} {V W : Finset Point} {H : Finset Shortcut}
  {later : Storage} {k : ℕ} {book : List Descriptor}
  {rs : List (Exchange.Record table T G)} {next : List (Exchange.Record table V H)}

theorem fixed_rows {a : Exchange.Record table T G} {b : Exchange.Record table V H}
    (left : a.lo.point=b.lo.point) (right : a.hi.point=b.hi.point) :
    a.handle.active.saved.rows=b.handle.active.saved.rows := by
  let l := a.handle.active
  let r := b.handle.active
  have first := first_columns l.frame l.valid.1 l.valid.2.1.1.le
  have points := l.valid.1.points
  rw [left] at first
  rw [left,right] at points
  have start := first.symm.trans (first_columns r.frame r.valid.1 r.valid.2.1.1.le)
  have len : l.saved.rows.size=r.saved.rows.size := by
    simpa using congrArg List.length (points.trans r.valid.1.points.symm)
  exact (CandidateTable.slice_at l.frame _ _ rfl rfl).symm.trans
    (CandidateTable.slice_at r.frame _ _ start len)

theorem fixed (mem : Memory later loc table xs) (codes : rs.map Key=next.map Key)
    (old : Anchored heap xs table rs book k) : Anchored later xs table next book k := by
  induction old generalizing next with
  | nil =>
    have empty : next=[] := List.map_eq_nil_iff.mp codes.symm
    subst next
    exact .nil
  | @cons r d n rs ds u ready tail ih =>
    cases next with
    | nil => contradiction
    | cons x more =>
      obtain ⟨eq,same⟩ := List.cons.inj codes
      obtain ⟨l,h,t,e⟩ := Key.projections (r:=r) (z_:=x) eq
      exact .cons (ready.move mem (by rw [fixed_rows l h]) t e) (ih same)

theorem slot_keys {sites : Sites table p q} :
    (inside sites).map Key=sites.slots := by
  induction sites with
  | done => rfl
  | step c tail ih =>
    cases c with
    | reverse => exact ih
    | forward p q arc sound width =>
      rw [inside,List.map_cons,ih]
      rfl

theorem fixed_slots {a b : SiteEnd S V H} {sites : Sites table p q} {target : Sites table a b}
    (mem : Memory later loc table xs) (codes : sites.slots=target.slots)
    (held : Anchored heap xs table (inside sites) book k) :
    Anchored later xs table (inside target) book k :=
  fixed mem (by rw [slot_keys,slot_keys,codes]) held

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
