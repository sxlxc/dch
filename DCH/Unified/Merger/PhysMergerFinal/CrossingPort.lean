module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingFetch
public import DCH.Unified.Merger.PhysMergerFinal.CrossingQuery
public import DCH.Unified.Merger.PhysMergerFinal.PivotCopy
public import DCH.Unified.Merger.TwoPhaseEngine.Station
import Mathlib.Tactic

/-! Place the crossing query directly in the registers of the column
search. The original tree and the two splice caches stay in place. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Fetch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {s : State} {z : SiteData} {l r : Loc} {line : Line} {east : Bool}
  {old fresh : ℕ} {x data : Data} {b : Bool} {h : Heap}

theorem input (a : CrossingRows x data b h z east l r line) : Input h z east l r line := by
  obtain ⟨_,lk⟩ := a.bound
  refine ⟨a.site,⟨_,lk,?_,?_⟩,a.next,a.prev,a.edge⟩
  · rw [←a.vertex];rfl
  simp [boundRow,a.ref,JoinDelete.optPtr]

def slots : Fin 11 ↪ Fin R_tp where
  toFun i := high (Fin.castLE (by decide : 11 ≤ 32) i)
  inj' := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

def load (east : Bool) := RegisterMap.program (machine east) slots

private theorem away (i : Fin 32) (hi : 11 ≤ i.val) (j) : slots j ≠ high i := by
  apply Fusion.slots_ne
  change j.val ≠ i.val
  omega

theorem load_runs {vs : List Loc} {phi : ℕ} {o : Heap}
    (src : Input s.heap z east l r line) (head : bankRegs s 0 = .ptr z.addr)
    (key : bankRegs s 1 = .ptr old) (copy : bankRegs s 2 = .ptr fresh)
    (tree : Padded s vs phi o) :
    ∃ t, (load east).Runs s t 21 s.size ∧ t.heap = s.heap ∧
      (query old fresh l r line).loaded t ∧ Padded t vs phi o ∧
      ∀ i : Fin 32, 11 ≤ i.val → bankRegs t i = bankRegs s i := by
  obtain ⟨v,go,hp,a,d,c,e⟩ :=
    runs (s:=RegisterMap.gather slots s) (old:=old) (fresh:=fresh) src head key copy
  have run := RegisterMap.runs _ slots s.reg go
  rw [RegisterMap.store_gather] at run
  let t := RegisterMap.store slots s.reg v
  have highKeep (i : Fin 32) (hi : 11 ≤ i.val) : bankRegs t i = bankRegs s i :=
    RegisterMap.outside slots s.reg v.reg (away i hi)
  have lowKeep (i : Fin 32) : (low t).reg i = (low s).reg i :=
    RegisterMap.outside slots s.reg v.reg (i:=port i) (fun _ => (Fusion.separate _ _).symm)
  have atSlot (i : Fin 11) : t.reg (slots i) = v.reg i := RegisterMap.inside ..
  refine ⟨t,run,hp,⟨(atSlot 6).trans a,(atSlot 7).trans d,(atSlot 8).trans c,
    (atSlot 9).trans e⟩,?_,highKeep⟩
  unfold Padded
  rw [lowKeep,lowKeep,lowKeep,highKeep 16 (by decide),highKeep 17 (by decide),
    highKeep 18 (by decide),highKeep 19 (by decide)]
  exact tree

end DCH.Unified.Merger.PhysMergerFinal.Start.Fetch
