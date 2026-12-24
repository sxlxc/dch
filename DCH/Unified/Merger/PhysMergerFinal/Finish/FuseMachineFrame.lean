module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineReads
import Mathlib.Tactic

/-! Carry a disjoint caller heap through every probe in the marker-gap program. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open Seek
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {job : Job} {js : List Job} {old src : Data} {P : Data → Heap → Prop}

theorem Access.frame {frame : Heap} (a : Access I root P src)
    (step : Preserved I root (fun x h => ∃ g, Split h g frame ∧ P x g)) :
    Access I root (fun x h => ∃ g, Split h g frame ∧ P x g) src where
  preserved := step
  state := by
    rintro x h ⟨g,sp,rep⟩
    have inc : Reads g h := fun rd => sp.read rd
    obtain ⟨st,links,allowed⟩ := a.state rep
    exact ⟨inc.state st,fun d => inc.links (links d),inc.allowed st allowed⟩
  header := by
    rintro x h k ps z qs ⟨g,sp,rep⟩ lab mask eq
    have inc : Reads g h := fun rd => sp.read rd
    obtain ⟨q,comp,read⟩ := inc.packed mask
    exact read.header (a.header rep lab comp eq)
  probe := by
    intro old x h k j js ex mask
    obtain ⟨g,sp,rep⟩ := ex.represented
    have inc : Reads g h := fun rd => sp.read rd
    obtain ⟨q,comp,read⟩ := inc.packed mask
    have prior : Executing I P old src x g (j::js) :=
      ⟨rep,ex.label,ex.running,ex.hosted⟩
    obtain ⟨ll,rr,one⟩ := a.probe prior comp
    exact ⟨ll,rr,read.found one.left,read.found one.right,one.origin,one.answer⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
