module
public import DCH.Unified.Merger.SpineBack.Routine
import Mathlib.Tactic

/-! The selective pass starts at the first renewed site and stops at the retained suffix.
The lane register may be null until the next change of polarity. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

def lane (w : SpineBack.Window) (d : Bool) : Fin 35 → Word :=
  fun i => if i = 18 then w.limit d
    else if i = 19 then ptr (w.sites.mid ++ w.sites.post)
    else if i = 21 then ptr w.sites.post else .nil

def pair (w : SpineBack.Window) := (Banks.store (lane w false) (lane w true) ∅).reg

def args (w : SpineBack.Window) := Banks.store
  (Wipe.inputs w.dirty w.limit) (Banks.store w.firstArgs (pair w) ∅).reg ∅ |>.reg

def fromSaved (w : SpineBack.Window) (s : ArchivePath.State) : Fin R_refresh → Word :=
  Function.update (Function.update (args w) 34 (s.reg 7)) 50 (s.reg 6)

theorem savedArgs {s : ArchivePath.State} {h j : Heap} (a : Handoff w s r h j) :
    fromSaved w s = args w := by
  have l : s.reg 7 = args w 34 := a.before
  have e : s.reg 6 = args w 50 := by
    rw [a.after]
    change front w.right = optPtr w.right.reverse.getLast?
    simp [front]
  rw [fromSaved,l,e,Function.update_eq_self,Function.update_eq_self]

end DCH.Unified.Merger.PhysMergerFinal.Selective
