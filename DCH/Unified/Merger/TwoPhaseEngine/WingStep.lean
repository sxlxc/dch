module
public import DCH.Unified.Merger.TwoPhaseEngine.ZoneTest
public import DCH.Unified.Merger.TwoPhaseEngine.Wings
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


open ColumnRay SymbolicApply FingerTree24Mut Set
namespace Wing
variable {s : State} {h : Heap} {east : Bool} {a b w : Loc}

def link (east : Bool) : Fin 10 := if east then 1 else 3
def target (east : Bool) : Fin 10 := if east then 9 else 8

/-- One step starts at a lane cache. The neighbor either holds its own
cache or names a cut whose directional field points at the landing cache. -/
def Hop (h : Heap) (east : Bool) (a b : Loc) :=
  ∃ ca ra j rj, h.lookup a.cache = some ca ∧ ca 6 = .ptr a.addr ∧
    h.lookup a.addr = some ra ∧ ra (link east) = .ptr j ∧ h.lookup j = some rj ∧
    ((rj 7 = .nil ∧ rj 2 = .ptr b.cache) ∨
      ∃ i cut, rj 7 = .ptr i ∧ h.lookup i = some cut ∧ cut (target east) = .ptr b.cache)

def hop (east : Bool) : Step R_tp 10 := .seqList [
  .copy (high 12) (high 13),.read (high 12) 6 (port 1),.read (port 1) (link east) (port 1),
  .read (port 1) 7 (port 2),.ifEq (port 2) (high 15)
    (.read (port 1) 2 (high 12)) (.read (port 2) (target east) (high 12))]

def At (s : State) (w a : Loc) :=
  bankRegs s 12 = .ptr a.cache ∧ bankRegs s 15 = .nil ∧ (Exact.point w).loaded s

theorem hop_runs (read : Hop h east a b) (cur : At s w a)
    (sub : CertRefine.Seed.Contains h s.heap) :
    ∃ t, ((hop east).toRoutine (port 27)).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      At t w b ∧ bankRegs t 13 = .ptr a.cache ∧
      ∀ j : Fin 32, j ≠ 12 → j ≠ 13 → bankRegs t j = bankRegs s j := by
  obtain ⟨ca,ra,j,rj,ha,addr,loc,nxt,rd,route⟩ := read
  obtain ⟨ptr,nil,args⟩ := cur
  change s.reg (high 12) = _ at ptr
  change s.reg (high 15) = _ at nil
  let t := ((((s.put (high 13) (.ptr a.cache)).put (port 1) (.ptr a.addr)).put
    (port 1) (.ptr j)).put (port 2) (rj 7)).put (high 12) (.ptr b.cache)
  have ex : (hop east).exec s = some t := by
    rcases route with ⟨none_,eq⟩|⟨i,cut,hit,lk,eq⟩
    · simp (disch := first | apply Exact.high_ne;decide | apply Fusion.ports;decide | exact apart (laneReg 15) _)
        [hop,Step.seqList,Step.exec,Store.put,t,ptr,sub _ _ ha,addr,sub _ _ loc,nxt,
          sub _ _ rd,none_,eq]
      simp [show high 15 ≠ port 2 from apart _ _,show high 15 ≠ port 1 from apart _ _,
        Exact.high_ne (show (15 : Fin 32) ≠ 13 by decide),nil]
    simp (disch := first | apply Exact.high_ne;decide | apply Fusion.ports;decide | exact apart (laneReg 15) _)
        [hop,Step.seqList,Step.exec,Store.put,t,ptr,sub _ _ ha,addr,sub _ _ loc,nxt,
          sub _ _ rd,hit,sub _ _ lk,eq]
    simp [show high 15 ≠ port 2 from apart _ _,show high 15 ≠ port 1 from apart _ _,
      Exact.high_ne (show (15 : Fin 32) ≠ 13 by decide),nil]
  have keep (j : Fin 32) (l : j ≠ 12) (r : j ≠ 13) : bankRegs t j = bankRegs s j := by
    change t.reg (high j) = _
    simp [t,Store.put,Exact.high_ne l,Exact.high_ne r,show high j ≠ port 1 from apart _ _,
      show high j ≠ port 2 from apart _ _];rfl
  refine ⟨_,(Step.sound _ _ ex).1,rfl,⟨Function.update_self ..,
    (keep 15 (by decide) (by decide)).trans nil,?_⟩,?_,keep⟩
  · simp (disch := decide) only [Exact.Query.loaded,keep];exact args
  change t.reg (high 13) = _
  simp [t,Store.put,Exact.high_ne (show (13 : Fin 32) ≠ 12 by decide),
    show high 13 ≠ port 1 from apart _ _,show high 13 ≠ port 2 from apart _ _]

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
