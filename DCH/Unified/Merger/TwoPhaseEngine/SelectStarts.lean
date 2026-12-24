module
public import DCH.Unified.Merger.TwoPhaseEngine.Flight
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {s : State} {h : Heap} {east : Bool} {l r : Loc} {a b : ColumnRay.Shot}

def Backlink (h : Heap) (v : Loc) :=
  ∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr

theorem selectCaches_runs (lc : Backlink s.heap l) (rc : Backlink s.heap r)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr r.cache) :
    ∃ t, ((selectTips east).toRoutine (port 27)).Runs s t 7 s.size ∧ t.heap = s.heap ∧
      Exact.Target t a true (.ptr l.addr) ∧ Exact.Target t b false (.ptr r.addr) := by
  obtain ⟨_,lk,la⟩ := lc
  obtain ⟨_,rd,ra⟩ := rc
  let t := (((s.put (port 1) (.ptr l.addr)).put (port 2) (.ptr r.addr)).put
    (high 12) (.ptr l.addr)).put (high 13) (.ptr r.addr)
  change s.reg (high _) = _ at pa pb
  have ev : (selectTips east).exec s = some t := by
    simp [selectTips,Step.exec,Step.seqList,pa,pb,lk,rd,la,ra,Store.put,t,
      Function.update_of_ne (show high (if east then 12 else 13) ≠ port 1 from apart _ _),
      Function.update_of_ne (show port 2 ≠ high 12 from (apart _ _).symm),
      Function.update_of_ne (Fusion.ports (i:=1) (j:=2) (by decide))]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_⟩
  · change t.reg (high 10) = _ ∧ t.reg (high 12) = _
    simp (disch := first | exact apart _ _ | apply Exact.high_ne;decide)
      [t,Store.put];exact ha
  change t.reg (high 11) = _ ∧ t.reg (high 13) = _
  simp (disch := first | exact apart _ _ | apply Exact.high_ne;decide)
    [t,Store.put];exact hb

/-- If the tips are nonconsecutive, sample the first covered locator
beside each tip. Its outward link goes straight back to the tip. -/
def selectStarts : Step R_tp 10 := .seqList [
  .read (high 12) 1 (port 1),.ifEq (port 1) (high 13) .skip
    (.seq (.read (high 13) 3 (high 13)) (.copy (port 1) (high 12)))]

def Starts (h : Heap) (l r : Loc) (p q : Word) :=
  ∃ row, h.lookup l.addr = some row ∧
    if row 1 = .ptr r.addr then p = .ptr l.addr ∧ q = .ptr r.addr
    else ∃ other, h.lookup r.addr = some other ∧ p = row 1 ∧ q = other 3

theorem selectStarts_runs {p q : Word} (read : Starts s.heap l r p q)
    (la : Exact.Target s a true (.ptr l.addr)) (rb : Exact.Target s b false (.ptr r.addr)) :
    ∃ t, (selectStarts.toRoutine (port 27)).Runs s t 6 s.size ∧ t.heap = s.heap ∧
      Exact.Target t a true p ∧ Exact.Target t b false q ∧
      ∀ i : Fin 32, 14 ≤ i.val → bankRegs t i = bankRegs s i := by
  obtain ⟨row,lk,cases_⟩ := read
  obtain ⟨ha,pl⟩ := la
  obtain ⟨hb,pr⟩ := rb
  change s.reg (high 12) = _ at pl
  change s.reg (high 13) = _ at pr
  let u := s.put (port 1) (row 1)
  have away (i) : u.reg (high i) = s.reg (high i) := Function.update_of_ne (apart _ _) ..
  have first : (Step.read (high 12) 1 (port 1)).exec s = some u := by
    rw [Step.exec_read _ _ _ pl lk]
  split at cases_
  next e =>
    obtain ⟨rfl,rfl⟩ := cases_
    have ev : selectStarts.exec s = some u := by
      apply Step.exec_seq first
      simp [Step.seqList,Step.exec,away,pr,show u.reg (port 1) = row 1 by simp [u,Store.put],e]
    exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,
      ⟨(away 10).trans ha,(away 12).trans pl⟩,⟨(away 11).trans hb,(away 13).trans pr⟩,fun i _ => away i⟩
  next e =>
    obtain ⟨other,rd,rfl,rfl⟩ := cases_
    let t := (u.put (high 13) (other 3)).put (high 12) (row 1)
    have ev : selectStarts.exec s = some t := by
      apply Step.exec_seq first
      simp [Step.seqList,Step.exec,away,pr,show u.reg (port 1) = row 1 by simp [u,Store.put],e,
        show u.heap.lookup r.addr = some other from rd,t,Store.put,
        show port 1 ≠ high 13 from (apart _ _).symm]
    refine ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,?_,?_,?_⟩
    · change t.reg (high 10) = _ ∧ t.reg (high 12) = _
      simp (disch := apply Exact.high_ne;decide) [t,Store.put,away];exact ha
    · change t.reg (high 11) = _ ∧ t.reg (high 13) = _
      simp (disch := apply Exact.high_ne;decide) [t,Store.put,away];exact hb
    intro i hi
    change t.reg (high i) = _
    simp (disch := apply Exact.high_ne; omega) [t,Store.put,away]
    rfl

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
