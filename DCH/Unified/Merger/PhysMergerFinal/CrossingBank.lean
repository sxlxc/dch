module
public import DCH.Unified.Merger.PhysMergerFinal.PivotCopy
import Mathlib.Tactic

/-! Transfer the live column tree to a scratch bank. The queue head
and both splice locators are still held in the original front bank.
The comparison needs their cache addresses and the two pivot keys. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace CrossingWire

def old (i : Fin Width) : Fin CopyWidth :=
  Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd 1 (Fin.castAdd 6 i)))

def column (i : Fin R_tp) : Fin CopyWidth :=
  old (Banks.right Entry.Width FrontWire.N (Banks.right FrontWire.M R_tp i))

def key : Fin CopyWidth :=
  Fin.castAdd 1 (Fin.castAdd 3 (Banks.right CursorWidth 1 0))

def source : Fin R_tp → FrontWire.Source CopyWidth :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (fun i => .copy (column i)) (high 0) (.copy (old (reg 1))))
    (high 1) (.copy key)) (high 2) (.copy copySlot))
    (high 12) (.read (old (reg 126)) 2)) (high 13) (.read (old (reg 127)) 2))
    (high 15) .clear

end CrossingWire

def loadCrossing : Routine (CopyWidth + R_tp) 10 := FrontWire.fill CrossingWire.source

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
  (w : Work r I J K G u b flip p xs h f s out) (t : CursorMem)

def crossingBank : State :=
  let base := {w.z with heap := (copied t w.a.pivot).heap}
  (((((base.put (high 0) (front w.addresses)).put (high 1) (.ptr w.a.pivot.cache)).put
    (high 2) (.ptr (copyAddr t))).put (high 12) (.ptr w.lo.cache)).put
    (high 13) (.ptr w.hi.cache)).put (high 15) .nil

theorem Work.crossing_head {z : SiteData} (head : w.sites.head? = some z) :
    bankRegs (crossingBank w t) 0 = .ptr z.addr := by
  have ptr : front w.addresses = .ptr z.addr := by
    rw [front,Work.addresses,List.head?_map,head]
    rfl
  simp (disch := first | apply Fusion.slots_ne;decide)
    only [crossingBank,bankRegs,Fusion.reg_saved,Store.put,high,Function.update_self,
      Function.update_of_ne,ptr]

theorem Work.crossing_args :
    bankRegs (crossingBank w t) 1 = .ptr w.a.pivot.cache ∧
    bankRegs (crossingBank w t) 2 = .ptr (copyAddr t) ∧
    bankRegs (crossingBank w t) 12 = .ptr w.lo.cache ∧
    bankRegs (crossingBank w t) 13 = .ptr w.hi.cache ∧
    bankRegs (crossingBank w t) 15 = .nil := by
  simp (disch := first | apply Fusion.slots_ne;decide)
    only [crossingBank,bankRegs,Fusion.reg_saved,Store.put,high,Function.update_self,
      Function.update_of_ne,and_self]

theorem Work.crossing_tree :
    Padded (crossingBank w t) (frontSource w.post).patch.rows w.q w.o := by
  simp (disch := first | apply Fusion.slots_ne;decide | exact Fusion.separate _ _)
    only [Padded,crossingBank,bankRegs,Fusion.reg_saved,Fusion.reg_low,Store.put,high,
      Function.update_of_ne]
  exact w.tree

variable {w t}
open CrossingWire

private theorem oldWord (a : Enclosed w t) (i : Fin Width) :
    (copied t w.a.pivot).reg (old i) = out.reg i := by
  rw [old,copied_reg]
  change ((t.extend (oldKey w.a.pivot)).extend (oldFields w.a.pivot)).reg _ = _
  simp only [Store.extend,Fin.addCases_left]
  exact congrFun a.writes.keep i

private theorem copyKey (v : Loc) :
    (copied t v).reg CrossingWire.key = .ptr v.cache := by
  rw [CrossingWire.key,copied_reg]
  change ((t.extend (oldKey v)).extend (oldFields v)).reg _ = _
  simp only [Store.extend,Fin.addCases_left]
  exact Banks.right_reg t.reg (oldKey v) t.heap 0

private theorem columnWord (a : Enclosed w t) (i : Fin R_tp) :
    (copied t w.a.pivot).reg (column i) = w.z.reg i := by
  rw [column,oldWord a]
  refine (congrArg (fun j : Memory => j.reg _) w.output).trans ?_
  unfold result
  exact (Banks.right_reg ..).trans (Banks.right_reg ..)

theorem Enclosed.copied_ext (a : Enclosed w t) :
    CertRefine.Seed.Contains w.ext (copied t w.a.pivot).heap := by
  obtain ⟨_,_,tree,split,_⟩ := a.frame
  have frame : Split (w.ext ∪ f) w.ext f := ⟨rfl,w.post.disjoint⟩
  intro i row rd
  exact copied_contains t _ _ _ (included tree.eq tree.sep _ _
    (included split.eq split.sep _ _ (frame.read rd)))

private theorem readCache (a : Enclosed w t) {v : Loc} (m : v ∈ w.data.lane b)
    {i : Fin 140} (ptr : w.t.reg (SpineFront.arg i) = .ptr v.addr) :
    (FrontWire.Source.read (old (reg i)) 2).Gives
      (copied t w.a.pivot) (.ptr v.cache) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,⟨_,lk,_,_,cache,_⟩,_⟩ := (w.post.lanes b).cells _ hj
  exact ⟨_,_,(oldWord a _).trans ((w.saved i).trans ptr),a.copied_ext _ _ lk,cache⟩

theorem Enclosed.loadCrossing_runs (a : Enclosed w t) (scratch : Fin R_tp → Word) :
    loadCrossing.Runs ((copied t w.a.pivot).extend scratch)
      ((copied t w.a.pivot).extend (crossingBank w t).reg) (2*R_tp) (copied t w.a.pivot).size := by
  have cols : FrontWire.Load (copied t w.a.pivot) (fun i => .copy (column i)) w.z.reg :=
    fun i => (columnWord a i).symm
  obtain ⟨_,_,_,span⟩ := w.post.model.span
  have lo : w.lo ∈ w.data.lane b := by simp [span]
  have hi : w.hi ∈ w.data.lane b := by simp [span]
  have head := cols.update (high 0) (x:=.copy (old (reg 1))) (w:=front w.addresses)
    ((oldWord a _).trans w.head).symm
  have prev := head.update (high 1) (x:=.copy CrossingWire.key) (w:=.ptr w.a.pivot.cache)
    (copyKey w.a.pivot).symm
  have now := prev.update (high 2) (x:=.copy copySlot) (w:=.ptr (copyAddr t))
    (copied_slot t _).symm
  have west := now.update (high 12) (readCache a lo w.west)
  have east := west.update (high 13) (readCache a hi w.east)
  exact FrontWire.fill_runs (east.update (high 15) (x:=.clear) (w:=.nil) rfl) scratch

end DCH.Unified.Merger.PhysMergerFinal.Start
