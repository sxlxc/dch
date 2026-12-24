module
public import DCH.Unified.Merger.SpineFront.MarkPacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath CutList

abbrev Full := Store (140+R_win) 10
abbrev core (v : Full) : Machine := v.base (R:=140) (K:=R_win)
def scratch : Fin R_win ↪ Fin (140+R_win) where
  toFun := Fin.natAdd 140
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
abbrev aux (v : Full) := RegisterMap.gather scratch v
abbrev main (i : Fin 140) := Fin.castAdd R_win i
def loadPatch : Step (140+R_win) 10 := .seqList [
  .copy (main 125) (scratch (win 16)),.copy (main 124) (scratch (win 30)),
  .copy (main 131) (scratch (win 45)),.copy (main 132) (scratch (win 46)),
  .copy (main 133) (scratch (win 47))]

theorem ne_main (i : Fin 140) (j : Fin R_win) : main i ≠ scratch j := by
  intro e
  have : i.val = 140 + j.val := congrArg Fin.val e
  omega

theorem different (i j : Fin 124) (h : i ≠ j) : scratch (win i) ≠ scratch (win j) :=
  scratch.injective.ne (fun e => h (Fin.ext (congrArg (@Fin.val R_win) e)))

theorem loadPatch_runs (v : Full) :
    ∃ y, (loadPatch.toRoutine (main 0)).Runs v y 10 v.size ∧
      core y = core v ∧ MarkInputs (core v) (aux y) := by
  let y := ((((v.put (scratch (win 16)) (v.reg (main 125))).put (scratch (win 30))
    (v.reg (main 124))).put (scratch (win 45)) (v.reg (main 131))).put (scratch (win 46))
    (v.reg (main 132))).put (scratch (win 47)) (v.reg (main 133))
  have ev : loadPatch.exec v = some y := by
    simp [loadPatch,Step.seqList,Step.exec,Store.put,y,ne_main]
  have go := (Step.sound _ (main 0) ev).1
  rw [show loadPatch.allocs = 0 by rfl,Nat.add_zero] at go
  refine ⟨y,go.mono (by decide) le_rfl,?_,rfl,?_,?_,?_,?_,?_⟩
  · unfold core Store.base
    congr 1
    funext i
    change y.reg (main i) = v.reg (main i)
    simp [y,Store.put,ne_main]
  all_goals
    have read (i : Fin R_win) : (aux y).reg i = y.reg (scratch i) := rfl
    rw [read]
    simp (disch := apply different; decide) only [y,Store.put,Function.update_of_ne,Function.update_self]
    rfl

def makePatch := Routine.seq (main 19) (loadPatch.toRoutine (main 0))
  (RegisterMap.program markFresh scratch)

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f (low s) owned ext x a lo hi rows l r)

include post

theorem PostSlab.make {v : Full} (eq : core v = s) {D : Directory} {pkt : Word}
    (cand : Candidates (bank s) x lo a.pivot hi pkt) (input : Supplied D f pkt false xs) :
    ∃ t y, makePatch.Runs v t (93 + xs.length * (208 + 3 * predClock polyOrient))
      (s.size + 4*xs.length + 1) ∧ (core t).reg = s.reg ∧ y.heap = s.heap ∧
      BuiltOwners D x a lo hi xs y (aux t) := by
  subst s
  obtain ⟨y,load,eq,ports⟩ := loadPatch_runs v
  obtain ⟨z,run,res⟩ := post.mark cand ports input
  have call := RegisterMap.runs _ scratch y.reg run
  unfold aux at call
  rw [RegisterMap.store_gather] at call
  refine ⟨_,aux y,(Routine.seq_runs (main 19) load call).mono (by omega)
    (max_le (by change v.size ≤ v.size + _ + _;omega) le_rfl),?_,ports.heap,?_⟩
  · rw [←eq]
    funext i
    exact RegisterMap.outside scratch y.reg z.reg (fun j => (ne_main i j).symm)
  unfold aux
  rw [RegisterMap.gather_store]
  exact res

end DCH.Unified.Merger.SpineFront
