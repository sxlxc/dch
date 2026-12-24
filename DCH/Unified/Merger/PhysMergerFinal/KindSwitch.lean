module
public import DCH.Unified.Merger.PhysMergerFinal.WallQuery
public import DCH.Unified.Merger.PhysMergerFinal.OldQuery
public import DCH.Unified.Merger.PhysMergerFinal.CrossingBank
import Mathlib.Tactic

/-! The stationary endpoint's descriptor determines which query to
load. Probe its kind using two scratch registers in the low bank. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

def kindRead (east : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) (if east then 3 else 2) (port 1),
  .read (port 1) 0 (port 1), .const 0 (port 2)]

def kindSwitch (east : Bool) (cross wall : Machine) : Machine :=
  .seq (port 27) ((kindRead east).toRoutine (port 27)) (ifEq (port 1) (port 2) cross wall)

def switchFee := 7

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}

theorem Work.stationary_kind (w : Work root I J K G u b flip p xs h f src out)
    (mem : z ∈ stream false w.hist) (east : Bool) :
    (if east then z.hi else z.lo).kind = .equality ∨
      (if east then z.hi else z.lo).kind = .established := by
  obtain ⟨τ,_,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  have at_ : (if east then z.hi else z.lo).matches τ east (if east then j else i) := by
    cases east
    · exact lo
    exact hi
  cases eq : (if east then j else i) with
  | equality e => rw [eq] at at_; exact .inl at_.1
  | selected c => rw [eq] at at_; exact .inr at_.1

theorem Enclosed.switch_input (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (east : Bool) {s : State} (hp : s.heap = (copied t w.a.pivot).heap)
    (head : bankRegs s 0 = .ptr z.addr) :
    ∃ v, v.heap = s.heap ∧ bankRegs v = bankRegs s ∧
      (∀ vs n o, Padded s vs n o → Padded v vs n o) ∧
      ((if east then z.hi else z.lo).kind = .equality ∨
        (if east then z.hi else z.lo).kind = .established) ∧
      ∀ cross wall : Machine, ∀ y k,
        (if (if east then z.hi else z.lo).kind = .equality then cross else wall).Runs v y k v.size →
        (kindSwitch east cross wall).Runs s y (switchFee + k) s.size := by
  let d := if east then z.hi else z.lo
  have sub := copied_contains t w.a.pivot
  rw [←hp] at sub
  obtain ⟨_,_,_,site,_⟩ := (a.stationary mem).header
  obtain ⟨_,_,lo,hi⟩ := a.bound_rows mem
  have bound : ∃ stop, s.heap.lookup d.addr = some (boundRow d stop) := by
    unfold d
    cases east
    · exact ⟨_,sub _ _ lo⟩
    exact ⟨_,sub _ _ hi⟩
  obtain ⟨_,rd⟩ := bound
  let v := ((s.put (port 1) (.ptr d.addr)).put (port 1) (.scalar d.kind.code)).put
    (port 2) (.scalar 0)
  have run : (kindRead east).exec s = some v := by
    have arg : s.reg (high 0) = .ptr z.addr := head
    cases east <;> simp [d] at rd <;>
      simp [kindRead,Step.seqList,Step.exec,v,d,Store.put,arg,sub _ _ site,rd,siteRow,boundRow]
  have keep : bankRegs v = bankRegs s := by
    funext i
    simp [bankRegs,Fusion.reg_saved,v,Store.put,apart]
  refine ⟨v,rfl,keep,?_,w.stationary_kind mem east,?_⟩
  · intro vs n o tree
    rw [Padded,keep]
    simp (disch := apply Fusion.ports; decide)
      only [Fusion.reg_low,v,Store.put,Function.update_of_ne]
    exact tree
  intro cross wall y k go
  have start : ((kindRead east).toRoutine (port 27)).Runs s v 5 s.size := (Step.sound _ _ run).1
  have choice : (ifEq (port 1) (port 2) cross wall).Runs v y (k + 1) (max v.size v.size) := by
    have eq : v.reg (port 1) = v.reg (port 2) ↔ d.kind = .equality := by
      simp (disch := apply Fusion.ports; decide) [v,Store.put]
      cases d.kind <;> norm_num [Kind.code]
    by_cases hit : d.kind = .equality
    · rw [ite_eq_left hit] at go
      exact ifEq_true (eq.mpr hit) go
    rw [ite_eq_right hit] at go
    exact ifEq_false (mt eq.mp hit) go
  exact (Routine.seq_runs (port 27) start choice).mono (by unfold switchFee; omega)
    (max_le le_rfl (max_le le_rfl le_rfl))

end DCH.Unified.Merger.PhysMergerFinal.Start
