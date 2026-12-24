module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitClassify
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply PerturbCmp Overlay FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

variable {s u t : State} {z : SiteData} {i : ℕ} {l r : ColumnRay.Shot} {g : Heap}

/-- Restore the worklist head and flag both facing boundaries on an inversion. -/
def markSplit : Step R_tp 10 := .seqList [
  .copy (high 10) (port 0), .clear (port 1),
  .ifEq (port 14) (port 1) (.copy (port 0) (port 0)) (.seqList [
    .read (port 0) 3 (port 2),.read (high 11) 2 (port 3),.const Kind.inverted.code (port 4),
    .write (port 2) 0 (port 4),.write (port 3) 0 (port 4)])]

def invertRow (b : BoundRec) (stop : Word) := boundRow { b with kind := .inverted } stop

def flagged (l r : ColumnRay.Shot) (h : Heap) :=
  (h.insert (l.bound true).addr (invertRow (l.bound true) l.stop)).insert
    (r.bound false).addr (invertRow (r.bound false) r.stop)

def FacingPorts (y : State) (l r : ColumnRay.Shot) :=
  y.reg (port 2) = .ptr (l.bound true).addr ∧ y.reg (port 3) = .ptr (r.bound false).addr

theorem Branch.mark (br : Branch z u t g i l r) (hp : s.heap = t.heap)
    (pl : bankRegs s 10 = .ptr l.site.addr) (pr : bankRegs s 11 = .ptr r.site.addr)
    {b : Bool} (bit : (low s).reg 14 = Shadow.bit b) :
    ∃ y, (markSplit.toRoutine (port 27)).Runs s y 14 s.size ∧
      y.reg (port 0) = .ptr l.site.addr ∧ bankRegs y = bankRegs s ∧
      y.reg (port 14) = Shadow.bit b ∧
      (b = true → FacingPorts y l r) ∧
      y.heap = (if b then flagged l r t.heap else t.heap) ∧
      Changes [(l.bound true).addr,(r.bound false).addr] t.heap y.heap := by
  change s.reg (high 10) = _ at pl
  change s.reg (high 11) = _ at pr
  change s.reg (port 14) = _ at bit
  let base := (s.put (port 0) (.ptr l.site.addr)).put (port 1) .nil
  cases b
  · let y := base.put (port 0) (.ptr l.site.addr)
    have ex : markSplit.exec s = some y := by
      simp (disch := first | apply Fusion.ports;decide | exact apart _ _)
        [markSplit,Step.exec,Step.seqList,Store.put,bit,Shadow.bit,pl,y,base]
    refine ⟨y,(Step.sound _ _ ex).1,by simp [y,Store.put],?_,?_,by simp,hp,by change Changes _ _ s.heap;rw [hp];exact .refl⟩
    · funext j;simp [bankRegs,Fusion.reg_saved,y,base,Store.put,apart]
    simp (disch := apply Fusion.ports;decide) [y,base,Store.put,bit]
  let a := (l.bound true).addr
  let d := (r.bound false).addr
  have ne : d ≠ a := by
    intro eq
    exact br.separate (a:=d) (by rw [eq];simp [a,Shot.cells]) (by simp [d,Shot.cells])
  have left : l.header l.l l.r 3 = .ptr a := rfl
  have right : r.header r.l r.r 2 = .ptr d := rfl
  have upd (e : BoundRec) (w : Word) :
      Function.update (boundRow e w) 0 (.scalar Kind.inverted.code) = invertRow e w := by
    funext j;fin_cases j <;> rfl
  let regs := ((base.put (port 2) (.ptr a)).put (port 3) (.ptr d)).put
    (port 4) (.scalar Kind.inverted.code)
  let y : State := ⟨regs.reg,flagged l r t.heap⟩
  have hpne (i j : Fin 32) : high i ≠ port j := apart _ _
  change (r.bound false).addr ≠ (l.bound true).addr at ne
  have ex : markSplit.exec s = some y := by
    simp (disch := first | apply Fusion.ports;decide | exact hpne _ _)
      [markSplit,Step.exec,Step.seqList,Store.put,bit,Shadow.bit,pl,pr,hp,br.left.site,br.right.site,
       left,right,br.left.bound,br.right.bound,upd,Finmap.lookup_insert_of_ne _ ne,y,regs,base,flagged,a,d]
  refine ⟨y,(Step.sound _ _ ex).1,?_,?_,?_,?_,rfl,?_⟩
  · simp (disch := apply Fusion.ports;decide) [y,regs,base,Store.put]
  · funext j;simp [bankRegs,Fusion.reg_saved,y,regs,base,Store.put,apart]
  · simp (disch := apply Fusion.ports;decide) [y,regs,base,Store.put,bit]
  · intro _; simp (disch := apply Fusion.ports;decide) [FacingPorts,y,regs,Store.put,a,d]
  exact .write (.write .refl (by simp) (Finmap.mem_of_lookup_eq_some br.left.bound) _)
    (by simp) (Finmap.mem_of_lookup_eq_some br.right.bound) _

end DCH.Unified.Merger.TwoPhaseEngine.Refine
