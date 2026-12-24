module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Ports

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands SymbolicCreate
open TieBookWrapper (Heap Mem)
open FingerTree24Mut (Step)
open scoped Classical

def updates (r : Fin WorkWidth → Word) : List (Fin Slab.Width × Word) :=
  routes.map fun (src,dst) => (dst,r src)

def loadRegs {n : ℕ} (xs : List (Fin n × Word)) (d : Fin n → Word) :=
  xs.foldl (fun reg (i,w) => Function.update reg i w) d

private theorem putCopy (r : Fin WorkWidth → Word) (d : Fin Slab.Width → Word) (h : Heap)
    (src : Fin WorkWidth) (dst : Fin Slab.Width) :
    (Banks.store r d h).put (outputPort dst) ((Banks.store r d h).reg (Fin.castAdd Slab.Width src)) =
      Banks.store r (Function.update d dst (r src)) h := by
  rw [Banks.left_reg]
  exact Banks.put_right ..

theorem loadArgs_runs (r : Fin WorkWidth → Word) (h : Heap) :
    (loadArgs.toRoutine (retirePort 8)).Runs (Banks.store r (fun _ => .nil) h)
      (Banks.store r (loadRegs (updates r) (fun _ => .nil)) h) 25 h.keys.card := by
  have go : loadArgs.exec (Banks.store r (fun _ => .nil) h) =
      some (Banks.store r (loadRegs (updates r) (fun _ => .nil)) h) := by
    unfold loadArgs updates loadRegs routes
    simp only [List.map_cons,List.map_nil,Step.seqList,Step.exec,List.foldl_cons,List.foldl_nil,Option.bind_some,putCopy]
  exact (Step.sound _ _ go).1

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
