module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitTable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitRequests
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPulse
import Mathlib.Tactic

/-! Collect old reverse-hit requests from the divider's signal registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore MergerBands DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open EnclosedSpan EnclosedSpan.SweepEdges.MachineArc
open BackPrep (Source)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {M : ℕ} {image : SourceMap M} {index : Loc → ℕ} {g : Heap} {r : Fin M → Word}
  {inv : Signals} {active side_ left right : Bool}
  {zl x w zr z : SiteData} {ln rn : Line} {e : BoundRec}

def send (image : SourceMap M) (active east : Bool) (i j : Fin 24) : Fin 9 → BackPrep.Source M :=
  ![if active then .copy (image (takeBank east i)) else .nil,
    .copy (image (takeBank east j)),.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def rows (image : SourceMap M) (left right : Bool) : Fin 8 → Fin 9 → BackPrep.Source M :=
  ![send image left false 1 6,send image left false 1 7,
    send image left false 0 2,send image left false 0 3,
    send image right true 0 2,send image right true 0 3,
    send image right true 1 6,send image right true 1 7]

def args (image : SourceMap M) (left right : Bool) (i : Fin logWidth) :=
  rows image left right ⟨i.val/9,by have h : i.val < 72 := i.isLt;omega⟩ ⟨i.val%9,by omega⟩

def record (image : SourceMap M) (left right : Bool) : Routine (M+logWidth) 10 :=
  Block.stage (image 51) (args image left right) (fill (List.finRange 8))

def logCost (image : SourceMap M) (left right : Bool) :=
  Dock.cost (image 51) (args image left right) + 1 + 264

private theorem row_args (image : SourceMap M) (left right : Bool) (r : Fin M → Word) (i : Fin 8) :
    Dock.data (args image left right) r ∘ row i = Dock.data (rows image left right i) r := by
  funext j
  have a : (⟨(row i j).val/9,by have h := (row i j).isLt;unfold logWidth at h;omega⟩ : Fin 8) = i :=
    Fin.ext (show (9*i.val+j.val)/9 = i.val by omega)
  have b : (⟨(row i j).val%9,by omega⟩ : Fin 9) = j :=
    Fin.ext (show (9*i.val+j.val)%9 = j.val by omega)
  simp only [Function.comp_apply,Dock.data,args,a,b]

private def Serves (g : Heap) (r : Cell) (out : Triple × Triple) :=
  ∃ t, (probe.toRoutine 3).Runs ⟨r,g⟩ ⟨t,g⟩ 32 g.keys.card ∧ result t = out

private theorem from_words (at_ : r ∘ image = inv) (i j : Fin 24)
    (get : active → inv (takeBank side_ i) = .ptr z.addr ∧
      inv (takeBank side_ j) = .ptr e.addr ∧ Reach index g e) :
    Serves g (Dock.data (send image active side_ i j) r) (side index active z e,origin index active z e) := by
  apply probe_runs rfl
  · cases active
    · rfl
    exact (congrFun at_ _).trans (get rfl).1
  · exact fun h => (congrFun at_ _).trans (get h).2.1
  exact fun h => (get h).2.2

def Both (index : Loc → ℕ) (g : Heap) (z : SiteData) :=
  Reach index g z.lo ∧ Reach index g z.hi

theorem record_runs (at_ : r ∘ image = inv) (nil : inv 51 = .nil)
    (west : left → held inv false x zl ln ∧ Both index g zl ∧ Both index g x)
    (east : right → held inv true w zr rn ∧ Both index g w ∧ Both index g zr)
    (free : LogBank) :
    ∃ t, (record image left right).Runs (Banks.store r free g) (Banks.store r t g)
        (logCost image left right) g.keys.card ∧
      t ∘ ledger = log index zl x w zr left right := by
  have task (i : Fin 8) : Serves g (Dock.data (args image left right) r ∘ row i)
      (triples index zl x w zr left right i,origins index zl x w zr left right i) := by
    rw [row_args]
    fin_cases i
    · exact from_words (side_:=false) (active:=left) (z:=zl) (e:=zl.lo) at_ 1 6
        (fun p => ⟨(west p).1 1,(west p).1 6,(west p).2.1.1⟩)
    · exact from_words (side_:=false) (active:=left) (z:=zl) (e:=zl.hi) at_ 1 7
        (fun p => ⟨(west p).1 1,(west p).1 7,(west p).2.1.2⟩)
    · exact from_words (side_:=false) (active:=left) (z:=x) (e:=x.lo) at_ 0 2
        (fun p => ⟨(west p).1 0,(west p).1 2,(west p).2.2.1⟩)
    · exact from_words (side_:=false) (active:=left) (z:=x) (e:=x.hi) at_ 0 3
        (fun p => ⟨(west p).1 0,(west p).1 3,(west p).2.2.2⟩)
    · exact from_words (side_:=true) (active:=right) (z:=w) (e:=w.lo) at_ 0 2
        (fun p => ⟨(east p).1 0,(east p).1 2,(east p).2.1.1⟩)
    · exact from_words (side_:=true) (active:=right) (z:=w) (e:=w.hi) at_ 0 3
        (fun p => ⟨(east p).1 0,(east p).1 3,(east p).2.1.2⟩)
    · exact from_words (side_:=true) (active:=right) (z:=zr) (e:=zr.lo) at_ 1 6
        (fun p => ⟨(east p).1 1,(east p).1 6,(east p).2.2.1⟩)
    · exact from_words (side_:=true) (active:=right) (z:=zr) (e:=zr.hi) at_ 1 7
        (fun p => ⟨(east p).1 1,(east p).1 7,(east p).2.2.2⟩)
  obtain ⟨t,run,eq⟩ := table_runs _ (triples index zl x w zr left right) (origins index zl x w zr left right) _ task
  have zero : r (image 51) = .nil := (congrFun at_ 51).trans nil
  exact ⟨t,(Block.stage_runs _ _ _ free zero run).mono le_rfl (max_le le_rfl le_rfl),eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
