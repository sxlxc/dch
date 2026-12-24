module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Density
import Mathlib.Tactic

/-! Read the successor of the right neighbor and locate its pin in at most six surviving sites. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Repin
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin Axis
open FingerTree24Mut (Step)
variable {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}
variable {s y : Machine} {a b head_ : Word}


def rest : Op := .skip
def walk : ℕ → Pin.Program
  | 0 => rest.toRoutine 20
  | n+1 => ifEq 19 20 (rest.toRoutine 20)
      (.seq 20 (test true) (ifEq 14 20 output (.seq 20 (advance.toRoutine 20) (walk n))))

def load : Op := .seqList [.read 0 1 18,.copy 1 19,.clear 20]

def enter : Pin.Program :=
  .seq 20 (load.toRoutine 20) (ifEq 18 20 (rest.toRoutine 20) (walk 6))

def code : Routine 128 10 := enter.bank 93

def cost (n : ℕ) := (Pin.rate + 11)*n+1

def budget := 10 + 1 + (cost 6 + 1)

structure Return (x : Data) (h g : Heap) (rs : Fin 128 → Word) : Prop where
  run : ∀ {u f}, Split u h f → ∃ t,
    code.Runs ⟨rs,u⟩ t budget u.keys.card ∧ Split t.heap g f
  keys : g.keys = h.keys
  same : ∀ i r, g.lookup i = some r → ∃ s, h.lookup i = some s ∧
    ∀ j : Fin 10, j ≠ 8 → s j = r j
  off : ∀ i, i ∉ x.all.map Loc.cache → g.lookup i = h.lookup i

end DCH.Unified.Merger.PhysMergerFinal.Finish.Repin
