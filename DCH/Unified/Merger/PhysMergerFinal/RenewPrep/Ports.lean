module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.ScratchRun

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands SymbolicCreate
open TieBookWrapper (Heap Mem)
open FingerTree24Mut (Step)

abbrev PrepWidth := (16+(16+ScratchWidth))+Slab.Width
abbrev WorkWidth := 16+(16+ScratchWidth)

def retireSrc (i : Fin 16) : Fin WorkWidth := Fin.castAdd _ i
def trimSrc (i : Fin 16) : Fin WorkWidth := Banks.right 16 _ (Fin.castAdd _ i)
def scanSrc (i : Fin ScratchWidth) : Fin WorkWidth := Banks.right 16 _ (Banks.right 16 _ i)
def retirePort (i : Fin 16) : Fin PrepWidth := Fin.castAdd _ (retireSrc i)
def outputPort (i : Fin Slab.Width) : Fin PrepWidth := Banks.right _ _ i
def smallPort (i : Fin 16) : Fin Slab.Width := Fin.castAdd _ i
def renewPort (i : Fin CreateRegs) : Fin Slab.Width :=
  Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32 (Fin.castAdd 16 i)))
def makePort (i : Fin 16) : Fin Slab.Width :=
  Banks.right 16 _ (Fin.castAdd 16 (Fin.castAdd 32 (Banks.right CreateRegs 16 i)))
def paintLeft (i : Fin 16) : Fin Slab.Width :=
  Banks.right 16 _ (Fin.castAdd 16 (Banks.right (CreateRegs+16) 32 (Fin.castAdd 16 i)))
def paintRight (i : Fin 16) : Fin Slab.Width :=
  Banks.right 16 _ (Fin.castAdd 16 (Banks.right (CreateRegs+16) 32 (Banks.right 16 16 i)))
def hookPort (i : Fin 16) : Fin Slab.Width := Banks.right 16 _ (Banks.right _ 16 i)

def routes : List (Fin WorkWidth × Fin Slab.Width) := [
  (retireSrc 2,smallPort 0),(trimSrc 11,smallPort 11),(trimSrc 12,smallPort 12),
  (retireSrc 0,hookPort 2),(retireSrc 3,hookPort 3),(retireSrc 9,hookPort 4),
  (trimSrc 6,makePort 0),(trimSrc 6,paintLeft 0),(trimSrc 6,paintRight 0),
  (scanSrc guardOut,renewPort cInGuards),(scanSrc markerOut,renewPort cInMarkers),
  (scanSrc vertexOut,renewPort cInVertices),(scanSrc gapOut,renewPort cInGaps)]

def loadArgs : Step PrepWidth 10 := .seqList
  (routes.map fun (src,dst) => .copy (Fin.castAdd Slab.Width src) (outputPort dst))

def workRoutine (j : Fin 10) (high : Bool) :=
  Banks.join (collectCuts j) (Banks.join trim (scratchRoutine high) gapOut) (Banks.right 16 _ gapOut)

def prepareRenew (j : Fin 10) (high : Bool := false) : Routine PrepWidth 10 :=
  .seq (retirePort 8) ((workRoutine j high).bank Slab.Width) (loadArgs.toRoutine (retirePort 8))

def workStore (c l v m g b : Fin 16 → Word) (h : Heap) : Store WorkWidth 10 :=
  Banks.store c (Banks.store l (scratchStore v m g b h).reg h).reg h

def prepStore (c l v m g b : Fin 16 → Word) (h : Heap) : Store PrepWidth 10 :=
  Banks.store (workStore c l v m g b h).reg (fun _ => .nil) h

/-- Project the bank expected by the unmodified slab routine. -/
def slabStore (t : Store PrepWidth 10) : Store Slab.Width 10 := ⟨t.reg ∘ outputPort,t.heap⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
