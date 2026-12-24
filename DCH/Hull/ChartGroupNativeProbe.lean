module

public import DCH.Hull.ChartGroupNativeCascade
import Mathlib.Tactic

/-! The rank search uses the same heap as the native join loop. The
incoming block word remains available across the three parameter loops. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open RecordFields

theorem stable : Stable Blocks.locate := by
  have count (twice : Bool) : Stable (Blocks.count twice) :=
    (script_stable (Blocks.advance twice) 3).loop _ _
  have log : Stable Blocks.logarithm := (script_stable _ _).seq (count true) _
  have div : Stable Blocks.quotient := (script_stable _ _).seq (count false) _
  have height : Stable Blocks.height := (script_stable _ _).seq (count true) _
  have param : Stable Blocks.parameters :=
    (script_stable _ _).seq (log.seq (div.seq height 0) 0) 0
  have walk : Stable Blocks.walk := (script_stable _ _).loop _ _
  exact param.seq ((script_stable _ _).seq walk 0) 0

def probe : Controller := (routine Blocks.locate 3).bank 12

def setup : Fragment := .seq (ops [.assignment (.copy 11 12),.assignment (.copy 10 20),
  .assignment (.copy 22 4),.assignment (.clear 5),.assignment (.clear 6),
  .assignment (.clear 23)]) checkRank

def search : Controller := .seq 11 probe (setup.code 11)
def execute : Controller := .seq 11 search cascade

def six (s : Registers) : Group.Mem :=
  ⟨(PointerMachine.Store.base (R:=12) (K:=12) s).reg,project s.heap⟩

def spare (s : Registers) := PointerMachine.Store.extra (R:=12) (K:=12) s

theorem prepare_probe (s : Registers) {n : ℕ} (addr : Route h → ℕ)
    (bs : Buckets (Route h)) (tab : Blocks.Table addr m ids bs)
    (old : Over m s.heap) (head : s.reg 10=front ids .nil)
    (level : Header.Level (s.reg 5) j) (big : 256≤j)
    (bound : 48*(j+1)+10*(plan (degree j) bs).levels+19≤n) :
    ∃t,probe.Runs s t n s.size ∧ t.heap=s.heap ∧ t.reg 22=s.reg 22 ∧
      t.reg 11=front ids .nil ∧ t.reg 10=front (ids.drop (plan (degree j) bs).levels) .nil := by
  have table : Blocks.Table addr (six s).heap ids bs :=
    tab.move (fun i hi => old i (tab.live _ hi))
  obtain ⟨v,run_,same,cut⟩ := Blocks.locate_runs (six s) table head level big
  let t : Registers := (store (extra s.heap) v).extend (spare s)
  have lift_ := stable.runs (extra s.heap) run_
  have bank := (routine Blocks.locate 3).bank_runs (spare s) lift_
  have eq : store (extra s.heap) (six s)=PointerMachine.Store.base (R:=12) (K:=12) s := by
    change (⟨_,RecordFields.heap (extra s.heap) (project s.heap)⟩ : PointerMachine.Store 12 9)=_
    rw [recover];rfl
  rw [eq,spare,Store.extend_base] at bank
  refine ⟨t,bank.mono bound (by simp [Store.size,six]),?_,?_,cut.original,cut.current⟩
  · change RecordFields.heap (extra s.heap) v.heap=_
    rw [same];exact recover _
  · change t.reg (Fin.natAdd 12 (10:Fin 12))=spare s 10
    simp only [t,Store.extend,Fin.addCases_right]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
