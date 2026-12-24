module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Sources
import Mathlib.Tactic

/-! Recover the column tree and load the fence caches for the selected rays. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}
open FrontWire (Source Load)
variable {k : ℕ} {regs : Register}

abbrev Board := Store StageWidth 10
def original (i : Fin Start.Width) : Fin StageWidth :=
  Fin.castAdd R_tp (Fin.castAdd Words (Fin.castAdd R_tp (argReg
    (Fin.castAdd Count (Fin.castAdd R_tp (CrossingWire.old i))))))

theorem Snapshot.original_reg (snap : Snapshot w t r) (a : Enclosed w t) (regs : Register)
    (i : Fin Start.Width) : (r.extend regs).reg (original i) = out.reg i := by
  rw [original]
  refine (Banks.left_reg ..).trans ?_
  let j := Fin.castAdd 3 (Fin.castAdd 1 (Fin.castAdd 6 i))
  change (table r).base.base.base.reg j = _
  rw [snap.recordEq,record]
  simp only [j,Store.extend,Fin.addCases_left]
  exact congrFun a.writes.keep i

def treeSlot (i : Fin R_tp) :=
  original (Banks.right Entry.Width FrontWire.N (Banks.right FrontWire.M R_tp i))

theorem Snapshot.tree_reg (snap : Snapshot w t r) (a : Enclosed w t) (regs : Register)
    (i : Fin R_tp) : (r.extend regs).reg (treeSlot i) = w.z.reg i := by
  rw [treeSlot,snap.original_reg a]
  conv_lhs => rw [w.output,result]
  exact (Banks.right_reg ..).trans (Banks.right_reg ..)

theorem Snapshot.cache (snap : Snapshot w t r) (a : Enclosed w t)
    (inc : Contains w.ext r.heap) (regs : Register)
    {v : Loc} (m : v ∈ w.data.lane b) {i : Fin 140}
    (ptr : w.t.reg (SpineFront.arg i) = .ptr v.addr) :
    (Source.read (original (reg i)) 2).Gives (r.extend regs) (.ptr v.cache) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,⟨_,lk,_,_,cache,_⟩,_⟩ := (w.post.lanes b).cells _ hj
  exact ⟨_,_,(snap.original_reg a _ _).trans ((w.saved i).trans ptr),inc _ _ lk,cache⟩

def ports : Fin R_tp → Source StageWidth :=
  Function.update (Function.update (Function.update (fun _ => .clear)
    (high 12) (.read (original (reg 126)) 2))
    (high 13) (.read (original (reg 127)) 2)) (high 16) (.copy (helper 16))

def arguments (w : Work root I J K G u b flip p xs h f src out) (g : Heap)
    (rows : List SiteData) : State :=
  ⟨Function.update (Function.update (Function.update (fun _ => .nil)
    (high 12) (.ptr w.lo.cache)) (high 13) (.ptr w.hi.cache))
    (high 16) (front (rows.map SiteData.addr)),g⟩

theorem arguments_regs (w : Work root I J K G u b flip p xs h f src out) (g : Heap)
    (rows : List SiteData) :
    let s := arguments w g rows
    bankRegs s 12 = .ptr w.lo.cache ∧ bankRegs s 13 = .ptr w.hi.cache ∧ bankRegs s 15 = .nil ∧
    bankRegs s 16 = front (rows.map SiteData.addr) := by
  simp (disch := apply Fusion.slots_ne;decide) [arguments,bankRegs,Fusion.reg_saved,high]

theorem Refreshed.setup (res : Refreshed a r regs rows k) (scratch : Register) :
    let s := arguments w r.heap rows
    (FrontWire.fill ports).Runs ((r.extend regs).extend scratch)
      ((r.extend regs).extend s.reg) (2*R_tp) r.size ∧
    (∀ z ∈ rows, Fixed.Source a s.heap z) ∧ Working w s.heap rows ∧ rows.length ≤ 24 := by
  intro s
  have clear : Load (r.extend regs) (fun _ : Fin R_tp => .clear) (fun _ => .nil) := fun _ => rfl
  obtain ⟨_,_,_,span⟩ := w.post.model.span
  have lo : w.lo ∈ w.data.lane b := by simp [span]
  have hi : w.hi ∈ w.data.lane b := by simp [span]
  have left := clear.update (high 12) (res.book.cache a res.work.inc regs lo w.west)
  have right := left.update (high 13) (res.book.cache a res.work.inc regs hi w.east)
  have head : (r.extend regs).reg (helper 16) = _ := (Banks.right_reg ..).trans res.head
  have src : Load (r.extend regs) ports s.reg :=
    right.update (high 16) (x:=.copy (helper 16)) head.symm
  exact ⟨FrontWire.fill_runs src scratch,res.sites.sources,res.work,res.sites.short.trans w.small⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
