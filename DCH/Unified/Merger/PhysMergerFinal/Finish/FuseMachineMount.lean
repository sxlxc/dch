module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachinePorts
import Mathlib.Tactic

/-! Install the interval and root in a register bank disjoint from all sixteen return slots. -/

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



open Codec MergerBands
open MergerInit.Machine (K)

private theorem packed_bound {a b c d e f g h i j k l m : ℕ}
    (room : a+b+c+d+e+f+g+h+8192+i+j+k+l ≤ m) :
    16 + (16 + (b + (16+a+c+e)) + 9) ≤ 35 + m := by omega

theorem mount_room : 16 + width ≤ R_core := by
  have room : predicateBank + PointerBridgeSearch.PtrRegs +
      SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R ≤ spare :=
    (MergerReplace.allowance _).property
  unfold predicateBank at room
  exact packed_bound room

variable {R : ℕ} (room : R_core ≤ R)

def mount : Fin width ↪ Fin (R+2+2) :=
  ((Banks.right 16 width).trans (Fin.castLEEmb (mount_room.trans room))).trans
    ((Fin.castAddEmb 2).trans (Fin.castAddEmb 2))

def preserve (i : Fin 16) : Fin (R+2+2) := Fin.castAdd 2 (Repack.place room i)

def pocket (R : ℕ) (i : Fin 2) : Fin (R+2+2) := Fin.natAdd (R+2) i

@[simp] theorem preserve_free (i : Fin 16) (j : Fin width) :
    preserve room i ≠ mount room j := by
  intro eq
  have bad := congrArg Fin.val eq
  change i.val = 16 + j.val at bad
  omega

@[simp] theorem pocket_free (i : Fin 2) (j : Fin width) :
    pocket R i ≠ mount room j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R+2+i.val = 16+j.val at bad
  have bound := mount_room.trans room
  omega

def load : Step (R+2+2) 10 :=
  .seqList [.copy (preserve room 9) (mount room (low 2)),
      .copy (pocket R 0) (mount room (high 0)),.copy (pocket R 1) (mount room (high 1))]

variable {room} {win : SpineBack.Window} {z : Store (R+2) 10}

/-- After repacking, prepare a private register bank for the gap scan. -/
theorem load_runs (top : z.reg (Repack.place room 9) = .ptr root) (win : SpineBack.Window) :
    ∃ t, ((load room).toRoutine (preserve room 8)).Runs (z.extend (save win)) t 5 z.size ∧
      t.heap = z.heap ∧ Queued root (sentinel win.sites.post) win.sites.mid
        (RegisterMap.gather (mount room) t) ∧
      ∀ i, t.reg (preserve room i) = z.reg (Repack.place room i) := by
  let y := z.extend (save win)
  let a := y.put (mount room (low 2)) (.ptr root)
  let b := a.put (mount room (high 0)) (save win 0)
  let c := b.put (mount room (high 1)) (save win 1)
  have rt : y.reg (preserve room 9) = .ptr root := by
    simp [y,Store.extend,preserve,top]
  have p (i : Fin 2) : y.reg (pocket R i) = save win i := by
    simp [y,pocket,Store.extend]
  have p0 : a.reg (pocket R 0) = save win 0 := by simp [a,Store.put,p]
  have p1 : b.reg (pocket R 1) = save win 1 := by simp [b,a,Store.put,p]
  have run : (load room).exec y = some c := by
    rw [load,Step.seqList,Step.exec,Step.exec,rt,Option.bind_some]
    change (Step.seqList [_,_]).exec a = _
    rw [Step.seqList,Step.exec,Step.exec,p0,Option.bind_some]
    change (Step.seqList [_]).exec b = _
    rw [Step.seqList,Step.exec,p1]
    all_goals simp
  refine ⟨c,(Step.sound _ (preserve room 8) run).1,rfl,?_,?_⟩
  · constructor <;>
      simp [RegisterMap.gather,c,b,a,Store.put,save]
  · intro i
    have orig : y.reg (preserve room i) = z.reg (Repack.place room i) := by
      simp [y,Store.extend,preserve]
    simp [c,b,a,Store.put,orig]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
