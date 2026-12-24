module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseBound
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkTarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {z : SiteData} {b : Bool} {p q l r w : Word} {f : Heap} {n : ℕ}

theorem miss_change {j : ℕ} {hit : Machine} (cur : (low s).reg 0 = .ptr z.addr)
    (miss : target s z b = .nil) (a : NoContact s z b p q l r w n f)
    (run : (chooseHit b hit).Runs s t j s.size) :
    ∃ work, (dispatch b).Runs s t work s.size := by
  have bound : ∃ x, s.heap.lookup (boundary z b).addr = some (boundRow (boundary z b) x) := by
    have rows := a.rows.lift a.part
    cases b
    · exact rows.lo
    exact rows.hi
  have res : NoContact (aimed s z b) z b p q l r w n f :=
    { a with
      anchor_ := (aimed_keep _ _ _ _ (by decide)).trans a.anchor_
      flags := (aimed_keep _ _ _ _ (by decide)).trans a.flags
      zero := (aimed_keep _ _ _ _ (by decide)).trans a.zero
      tail := (aimed_keep _ _ _ _ (by decide)).trans a.tail }
  obtain ⟨u,k,go,hp,bank,ptr,fee⟩ := allReversed_runs (aimed_pos cur b) res
  have eq : saved (aimed s z b) (arg 7) = saved (aimed s z b) (arg 9) :=
    (aimed_target ..).trans (miss.trans res.zero.symm)
  have one := read_runs cur ((swapSplit a.part).read a.head) bound
  have both (r : Machine) : (chooseHit b r).Runs s u (3+1+(k+1)) s.size :=
    (Routine.seq_runs (port 27) one (ifEq_true (Q:=r) eq go)).mono
      le_rfl (by change max s.size (max s.size s.size) ≤ _;omega)
  have same := same_result run (both hit)
  subst t
  exact ⟨_,both (Crossing.emit b)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
