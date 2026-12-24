module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Placement
import Mathlib.Tactic

/-! The rightmost thirty-two registers hold the temporary index
throughout the loop, including its root for reclamation. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

abbrev Device := Width + 32
abbrev Memory := Store Device 10
abbrev Hardware := Routine Device 10
abbrev Scratch := Fin 32 → Word

abbrev port32 (i : Fin 32) := Fin.natAdd Width i
abbrev reg (i : Fin Width) := Fin.castAdd 32 i
abbrev guard := reg jump

def state (u : Triple) (z : Aux) (r : Scratch) : Memory := (u.extend z).extend r

variable {r₀ : Scratch} {move : Move}


def openIndex : Step Device 10 := .seq
  (.read (reg (main (primary (port 0)))) 7 (port32 31))
  (.read (reg (main (primary (port 0)))) 8 (port32 30))

def setFingers : Step Device 10 := .seqList [
  .copy (port32 24) (reg (aux 1)), .copy (port32 25) (reg (aux 2)), .clear (reg (aux 3))]

def execute : Hardware := .seq guard
  (RegisterMap.program Build.build (Banks.right Width 32))
  (.seq guard (setFingers.toRoutine guard) (.seq guard (program.bank 32)
    (RegisterMap.program Splitter.reclaimOpenRoutine (Banks.right Width 32))))

def indexed : Hardware := .seq guard (openIndex.toRoutine guard) execute

@[simp] theorem state_main (u : Triple) (z : Aux) (r : Scratch) (i : Fin N) :
    (state u z r).reg (reg (main i)) = u.reg i := (Banks.left_reg ..).trans (main_get' ..)

@[simp] theorem state_aux (u : Triple) (z : Aux) (r : Scratch) (i : Fin 9) :
    (state u z r).reg (reg (aux i)) = z i := (Banks.left_reg ..).trans (aux_get ..)

@[simp] theorem state_scratch (u : Triple) (z : Aux) (r : Scratch) (i : Fin 32) :
    (state u z r).reg (port32 i) = r i := Banks.right_reg ..

@[simp] theorem state_heap (u : Triple) (z : Aux) (r : Scratch) : (state u z r).heap = u.heap := rfl

theorem scratch_put (u : Triple) (z : Aux) (r : Scratch) (i : Fin 32) (w : Word) :
    (state u z r).put (port32 i) w = state u z (Function.update r i w) := put_right ..

theorem aux_put (u : Triple) (z : Aux) (r : Scratch) (i : Fin 9) (w : Word) :
    (state u z r).put (reg (aux i)) w = state u (Function.update z i w) r := by
  simp only [state,reg,aux,put_left,put_right]

def init (z : Aux) (r : Scratch) :=
  Function.update (Function.update (Function.update z 1 (r 24)) 2 (r 25)) 3 (.nil : Word)

theorem setFingers_runs (u : Triple) (z : Aux) (r : Scratch) :
    (setFingers.toRoutine guard).Runs (state u z r) (state u (init z r) r) 5 u.size :=
  (Step.sound _ _ (by simp only [setFingers,Step.seqList,Step.exec,aux_put,init,
    state_scratch,Option.bind_some])).1

theorem openIndex_runs {i : ℕ} {row : TieBookWrapper.Row} (ptr : u.reg (primary (port 0)) = .ptr i)
    (hdr : u.heap.lookup i = some row) :
    ∃ r, (openIndex.toRoutine guard).Runs (state u z r₀) (state u z r) 3 u.size ∧
      r 31 = row 7 ∧ r 30 = row 8 := by
  let r := Function.update (Function.update r₀ 31 (row 7)) 30 (row 8)
  have reads : openIndex.exec (state u z r₀) = some (state u z r) := by
    simp [openIndex,Step.exec,scratch_put,r,ptr,hdr]
  exact ⟨r,(Step.sound _ _ reads).1,rfl,rfl⟩

theorem execute_runs {r : Splitter.Mem} {out : Triple} {z' : Aux} {q work cap : ℕ}
    {tree : Heap} (z : Aux)
    (build : Build.build.Runs ⟨r₀,u.heap⟩ r k cap)
    (rep : Splitter.OpenTreeRep r xs q tree u.heap)
    (run : program.Runs ((replace u r.heap).extend (init z r.reg)) (out.extend z') work cap)
    (sep : TieBookWrapper.Split out.heap tree g) :
    ∃ r', execute.Runs (state u z r₀) (state (replace out g) z' r')
      (k+1+(5+1+(work+1+(22*tree.keys.card+15)))) cap := by
  have live : Splitter.OpenTreeRep ⟨r.reg,out.heap⟩ xs q tree g :=
    ⟨rep.shape,sep.eq,sep.sep,rep.left,rep.right,rep.count,rep.null,rep.unit⟩
  obtain ⟨v,reclaim,eq⟩ := Splitter.reclaimOpenRoutine_runs live
  have first : (RegisterMap.program Build.build (Banks.right Width 32)).Runs
      (state u z r₀) (state (replace u r.heap) z r.reg) k cap := Banks.right_runs build
  have last : (RegisterMap.program Splitter.reclaimOpenRoutine (Banks.right Width 32)).Runs
      (state out z' r.reg) (state (replace out v.heap) z' v.reg) (22*tree.keys.card+15) out.size :=
    Banks.right_runs reclaim
  rw [eq] at last
  have tail := Routine.seq_runs guard (program.bank_runs r.reg run) last
  exact ⟨_,(Routine.seq_runs guard first (Routine.seq_runs guard (setFingers_runs _ _ _) tail)).mono le_rfl
    (max_le le_rfl (max_le first.output_size (max_le le_rfl run.output_size)))⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
