module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Transfer
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordWire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Block
open BackPrep (Source storeReg)
open RegisterMap (gather store)
open WireToBack (WireToBackWidth)
abbrev accessSize (M : ℕ) := 8 + (M + WireToBackWidth)
abbrev extraSpace (M : ℕ) := LogSize + accessSize M
abbrev A (M : ℕ) := 3+extraSpace M
abbrev W (M : ℕ) := count (A M)

def journalEmbedding (M : ℕ) : Fin LogSize ↪ Fin (extraSpace M) := Fin.castAddEmb (accessSize M)

def logEmbedding (M : ℕ) := (Fin.castAddEmb 4096 (n:=80+32)).trans (journalEmbedding M)

def undo (M : ℕ) := (journalEmbedding M).trans (spare (extraSpace M))
def workroom (M : ℕ) := (Banks.right LogSize (accessSize M)).trans (spare (extraSpace M))

theorem log_off (M : ℕ) (i : Fin LogSize) (j : Fin (accessSize M)) :
    undo M i ≠ workroom M j := by
  intro eq
  have e := congrArg Fin.val ((spare (extraSpace M)).injective eq)
  change i.val = LogSize + j.val at e
  omega

def rims (M : ℕ) : Fin 8 ↪ Fin (W M) :=
  (Fin.castAddEmb (M+WireToBackWidth)).trans (workroom M)

def members (M : ℕ) : Fin M ↪ Fin (W M) :=
  (Fin.castAddEmb WireToBackWidth).trans ((Banks.right 8 _).trans (workroom M))

def hold (M : ℕ) : Fin WireToBackWidth ↪ Fin (W M) :=
  (Banks.right M _).trans ((Banks.right 8 _).trans (workroom M))

theorem rims_off (M : ℕ) (i : Fin WindowSize) (j : Fin 8) :
    bundle (extraSpace M) i ≠ rims M j := free_space _ i (Fin.natAdd LogSize (Fin.castAdd _ j))

def reading (M : ℕ) := Dock.pair _ _ (rims_off M)

theorem reading_off (M : ℕ) (i : Fin (WindowSize + 8)) (j : Fin (M+WireToBackWidth)) :
    reading M i ≠ workroom M (Fin.natAdd 8 j) := by
  refine pair_off _ _ (fun k => free_space _ k (Fin.natAdd LogSize _)) ?_ i
  intro k eq
  have f : workroom M (Fin.castAdd (M+WireToBackWidth) k) =
      workroom M (Fin.natAdd 8 j) := eq
  have e := congrArg Fin.val ((workroom M).injective f)
  change k.val = 8 + j.val at e
  omega

theorem members_off (M : ℕ) (i : Fin (WindowSize + 8)) (j : Fin M) :
    reading M i ≠ members M j := reading_off M i (Fin.castAdd _ j)

def aligned (M : ℕ) := Dock.pair _ _ (members_off M)

theorem aligned_off (M : ℕ) (i : Fin (WindowSize+8+M)) (j : Fin LogSize) :
    aligned M i ≠ undo M j := by
  refine pair_off _ _ ?_ (fun k => (log_off M j (Fin.natAdd 8 (Fin.castAdd _ k))).symm) i
  exact pair_off _ _ (fun k => free_space _ k (journalEmbedding M j))
    (fun k => (log_off M j (Fin.castAdd _ k)).symm)

def supplying (M : ℕ) := Dock.pair _ _ (aligned_off M)

theorem hold_off (M : ℕ) (i : Fin (Space M)) (j : Fin WireToBackWidth) :
    supplying M i ≠ hold M j := by
  refine pair_off _ _ ?_ (fun k => log_off M k (Fin.natAdd 8 (Fin.natAdd M j))) i
  refine pair_off _ _ (fun k => reading_off M k (Fin.natAdd M j)) ?_
  intro k eq
  have t := (workroom M).injective eq
  have e := congrArg Fin.val t
  change 8 + k.val = 8 + (M+j.val) at e
  omega

def send (M : ℕ) := ports (Reserve (area (A M)))

private theorem noOverlap {m n : ℕ} (x : Fin n) (j : Fin m) :
    Fin.natAdd m x ≠ Fin.castAdd n j := by
  intro eq
  have e := congrArg Fin.val eq
  change m + x.val = j.val at e
  omega

theorem send_off (M : ℕ) (i j : Fin WireToBackWidth) : hold M i ≠ send M j := by
  intro eq
  let x := Fin.natAdd Start.Refinement.Slots
    (Fin.natAdd (R_win+DisjointCoreTwoPhase.R_tp) (later (A M)
      (Fin.natAdd 3 (Fin.natAdd LogSize (Fin.natAdd 8 (Fin.natAdd M i))))))
  have v : Banks.right Start.Probe.TableWidth (extra (Reserve (area (A M))))
      (Fin.natAdd WireToBackWidth x) = Banks.right _ _ (Fin.castAdd (Reserve (area (A M))) j) := eq
  have k := (Banks.right _ _).injective v
  exact noOverlap x j k

def nilIx := mainIx (DisjointCoreTwoPhase.port 8)
def fromRim := Fin.castAdd 8 nilIx
def blankIx : Fin WireToBackWidth := WireToBack.wirePort 8

def form (M : ℕ) :=
  Dock.load _ _ (rims_off M) nilIx exterior (loadEdges.toRoutine 2)

def formCost := Dock.cost nilIx exterior + 1 + loadEdges.cost

structure Lookup (M : ℕ) where
  args : Fin M → Source (WindowSize+8)
  call : Routine M 10
  inputs : Bool → LaneInputs M

def Lookup.read {M} (a : Lookup M) := Dock.load _ _ (members_off M) fromRim a.args a.call

def Lookup.place {M} (a : Lookup M) (b : Bool) :=
  transfer _ _ (hold_off M) _ (send_off M) (origin M nilIx) blankIx (loadArgs b a.inputs)

def Lookup.program {M} (a : Lookup M) (b : Bool) :=
  let i := bundle (extraSpace M) nilIx
  Routine.seq i (form M) (.seq i a.read (a.place b))

def Lookup.fixed {M} (a : Lookup M) (b : Bool) :=
  formCost + 1 + (Dock.cost fromRim a.args + 1 + 1 +
    transferCost (origin M nilIx) blankIx (loadArgs b a.inputs))

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
