module

public import DCH.Hull.ChartEpochPointEditor
import Mathlib.Tactic

/-! The tagged epoch's functional scan visits live primary addresses
in descending order. A live list therefore requires only a front
insertion or one splice on deletion, even after a rank carry. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine Parametric Kinetic Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {hp : VerticalHeap H D}
  {b : TicketBook} {j : ℕ}

theorem install_scan (s : TaggedPhase hs hp b j) (p : Point) (big room fresh permit) :
    (s.install p big room fresh permit).ret.scan.ret=p::s.scan.ret := by
  let z := s.frame.add p big room fresh
  have observed := s.frame.add_read p big room fresh
  have name : z.data.primary.address=s.count := observed.1.trans s.numbered
  have read : ∀i,z.after.read i=if i=s.count then some p else s.frame.read i := by
    intro i;rw [←name];exact observed.2.2 i
  change (LocalPhase.scan z.after.read z.after.epoch.count).ret=
    p::(LocalPhase.scan s.frame.read s.count).ret
  rw [z.count,(LocalPhase.scan_ok ..).1,(LocalPhase.scan_ok ..).1,List.range_succ,
    List.reverse_append]
  change ((s.count::(List.range s.count).reverse).filterMap z.after.read)=_
  rw [List.filterMap_cons,read,ite_eq_left rfl]
  apply congrArg (List.cons p)
  apply List.filterMap_congr
  intro i hi
  have less := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [read,ite_eq_right less.ne]

theorem remove_scan (s : TaggedPhase hs hp b j) (p : Point) (big member) :
    (s.remove p big member).ret.scan.ret=s.scan.ret.erase p := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
  let i := k.ret.1.1
  let c := k.ret.1.2
  let z := s.frame.erase i c k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  have eq : s.frame.read i=some p := by
    have pos : s.frame.epoch.head.directory.cells i=some c := k.ret.2.1
    have live : c.live=true := k.ret.2.2.1
    have line : c.line=p := k.ret.2.2.2
    simp [Frame.read,Directory.lineAt,pos,live,line]
  have read : ∀r,z.after.read r=if r=i then none else s.frame.read r :=
    (s.frame.erase_read i c k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).2
  rw [s.scan_ok.1.erase_eq_filter]
  change (LocalPhase.scan z.after.read z.after.epoch.count).ret=
    (LocalPhase.scan s.frame.read s.count).ret.filter _
  rw [z.count,(LocalPhase.scan_ok ..).1,(LocalPhase.scan_ok ..).1]
  change (List.range s.count).reverse.filterMap z.after.read=_
  generalize (List.range s.count).reverse=xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.filterMap_cons,read,ih]
    by_cases same : r=i
    · subst r;simp [eq]
    cases hit : s.frame.read r with
    | none => simp [same,hit]
    | some q =>
      have ne : q≠p := by
        intro e;subst q
        exact same (Option.some.inj ((s.names _ _ hit).symm.trans (s.names _ _ eq)))
      simp [same,hit,ne]

theorem add_scan (s : Tagged hs hp j) (p : Point) (big room fresh) :
    (s.add p big room fresh).ret.data.scan.ret=p::s.data.scan.ret :=
  install_scan (s.data.rebase (s.book.intern_ok p).1) p big room fresh
    (s.book.intern_ok p).2.1

theorem erase_scan (s : Tagged hs hp j) (p : Point) (big member) :
    (s.erase p big member).ret.data.scan.ret=s.data.scan.ret.erase p :=
  remove_scan s.data p big member

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
