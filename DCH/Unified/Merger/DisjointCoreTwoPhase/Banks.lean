module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RaySite
public import DCH.Unified.Merger.DisjointCoreFront.Walk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

abbrev State := Store R_tp 10
abbrev Machine := Routine R_tp 10
abbrev color (s : State) := s.base (R:=Color.R) (K:=R_core)
abbrev low (s : State) := Splitter.ClosedTree.base (color s)
abbrev saved (s : State) := s.extra (R:=Color.R) (K:=R_core)
def port (i : Fin 32) : Fin R_tp := Fin.castAdd R_core (Color.port i)
def slot (i : Fin R_core) : Fin R_tp := Fin.natAdd Color.R i

def embed (a : Splitter.Code) : Machine := (Splitter.ClosedTree.liftCode a).bank R_core

variable {s : State} {w peak : ℕ}

theorem color_runs {a : Routine Color.R 10} {u : Color.State}
    (go : a.Runs (color s) u w peak) :
    ∃ t, (a.bank R_core).Runs s t w peak ∧ color t = u ∧ saved t = saved s := by
  have call := a.bank_runs (saved s) go
  have eq : (color s).extend (saved s) = s := Store.extend_base _
  rw [eq] at call
  refine ⟨_,call,Store.base_extend ..,?_⟩
  funext i
  simp [saved,Store.extend,Store.extra]

theorem lift_runs {a : Routine Color.R 10} {u : Splitter.Mem}
    (go : Splitter.ClosedTree.Run a (low s) u w peak) :
    ∃ t, (a.bank R_core).Runs s t w peak ∧ low t = u ∧ saved t = saved s := by
  obtain ⟨f,run⟩ := go ((color s).extra (R:=32) (K:=SymbolicApply.MarkRegs))
  have eq : (low s).extend ((color s).extra (R:=32) (K:=SymbolicApply.MarkRegs)) =
      color s := Store.extend_base _
  rw [eq] at run
  obtain ⟨t,call,out,k⟩ := color_runs run
  exact ⟨_,call,by rw [low,out];exact Store.base_extend ..,k⟩

theorem embed_runs {a : Splitter.Code} {u : Splitter.Mem}
    (go : a.Runs (low s) u w peak) :
    ∃ t, (embed a).Runs s t w peak ∧ low t = u ∧ saved t = saved s :=
  lift_runs (Splitter.ClosedTree.lifted go)

def C_slice := Scan.fee
def scanRoutine (back : Bool) : Machine := (Scan.code back).bank R_core

open DisjointCoreTwoPhase.Scan
theorem scanRoutine_runs {z : SiteData} {back : Bool} {p q l r next stop : Word}
    {ray : SymbolicApply.SymShortcut} {vs : List PerturbCmp.TaggedPoint}
    (cur : (low s).reg 0 = .ptr z.addr)
    (ready : Scan.Ready s.heap z back ray p q l r next stop vs) (ne : vs ≠ []) :
    ∃ t k, (scanRoutine back).Runs s t k s.size ∧ saved t = saved s ∧
      t.heap = change s.heap z back p q l r next stop ((low t).reg 3) ∧
      (low t).reg 0 = .ptr z.addr ∧ (low t).reg 2 = exit ray vs .nil ∧
      (low t).reg 3 = lastAt s.heap back ray vs (if back then r else l) .nil ∧
      sliceLen t.heap (back,updated z back) = (rest ray vs).length + 1 ∧
      (∀ d ∈ (boundary z back).line, ∀ row : TieBookWrapper.Row,
        sliceLen (change (s.heap.insert d.addr row) z back p q l r next stop ((low t).reg 3))
          (back,updated z back) = (rest ray vs).length + 1) ∧
      k + siteReserve (updated z back) + C_slice*(sliceLen t.heap (back,updated z back) - 1) ≤
        siteReserve z + C_slice*sliceLen s.heap (back,z) + 27 := by
  obtain ⟨u,k,run,h,a,b,last,len,fr,fee⟩ := code_runs cur ready ne
  obtain ⟨t,call,out,keep⟩ := lift_runs run
  have heap : t.heap = u.heap := congrArg Store.heap out
  have eq : siteReserve (updated z back) = siteReserve z := by cases back <;> rfl
  refine ⟨t,k,call,keep,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [heap,out];exact h
  · rw [out];exact a
  · rw [out];exact b
  · rw [out];exact last
  · rw [heap];exact len
  · rw [out];exact fr
  rw [heap,eq]
  change k + _ + Scan.fee * _ ≤ _ + Scan.fee * sliceLen (low s).heap _ + _
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
