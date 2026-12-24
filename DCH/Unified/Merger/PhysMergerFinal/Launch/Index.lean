module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Program
import Mathlib.Tactic

/-! The worklist contains each site exactly once. This identifies the two flags at a specified index. The index lookup is safe on short queues and reverse sites. -/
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

variable {i : Fin 24} {y : StoreAt}

theorem unique_sites (w : Work root I J K G u b flip p xs h f src out) : w.sites.Nodup := by
  have nd : (w.sites.flatMap SiteData.ids).Nodup := w.unique
  generalize w.sites = rows at nd ⊢
  induction rows with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    exact List.nodup_cons.mpr ⟨fun m => nd.2.2 _ (by simp [SiteData.ids] : z.addr ∈ z.ids)
      _ (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩) rfl,ih nd.2.1⟩

theorem read_at {y : TableMem} (bits : Probe.Reading w y) (mem : z ∈ stream false w.hist)
    (entry : w.sites[i.val]? = some z) : ∀ back, w.Decides z back (y.extra (pos back i)) := by
  obtain ⟨j,other,ok⟩ := bits z mem
  obtain ⟨h₁,e₁⟩ := List.getElem?_eq_some_iff.mp entry
  obtain ⟨h₂,e₂⟩ := List.getElem?_eq_some_iff.mp other
  have eq := (unique_sites w).getElem_inj_iff.mp (e₁.trans e₂.symm)
  obtain rfl : i = j := Fin.ext eq
  exact ok

def argReg (i : Fin TableWidth) : Fin Header := Fin.castAdd 1 (Fin.castAdd 3 i)
def seekBank : Fin R_tp → Source Header :=
  Function.update (fun _ => .clear) (high 0) (.copy (argReg (editArg 1)))

def seekOnly (side : Bool) (i : Fin 24) : Routine Width 10 :=
  .seq (Banks.right Header R_tp (port 27)) (FrontWire.fill seekBank)
    (RegisterMap.program (seekAt side i) (Banks.right Header R_tp))

def regAt (j : Fin 32) : Fin Width := Banks.right Header R_tp (high j)
def flagAt (back : Bool) (i : Fin 24) : Fin Width := Fin.castAdd R_tp (argReg (flag back i))
def selectTime := 2*R_tp + 1 + seekFee

theorem seekQueue_runs (b : Bool) (i : Fin 24) {rows : List SiteData}
    (work : Worklist y.heap rows)
    (head : y.base.reg (argReg (editArg 1)) = front (rows.map SiteData.addr)) :
    ∃ v, (seekOnly b i).Runs y v selectTime y.size ∧ tableMem v = tableMem y ∧
      v.reg (regAt 15) = .nil ∧ v.reg (regAt 0) = Seek.target b rows[i.val]? := by
  let k := front (rows.map SiteData.addr)
  let r := Function.update (fun _ : Fin R_tp => Word.nil) (high 0) k
  have spec : Load y.base seekBank r := by
    have clear : Load y.base (fun _ : Fin R_tp => .clear) (fun _ => .nil) := fun _ => rfl
    exact clear.update (high 0) (x:=.copy (argReg (editArg 1))) (w:=k) head.symm
  have init := FrontWire.fill_runs spec y.extra
  rw [Store.extend_base] at init
  let s : State := ⟨r,y.base.heap⟩
  have ptr : bankRegs s 0 = front (rows.map SiteData.addr) := by
    change r (high 0) = k
    exact Function.update_self ..
  let m := FindCrossing.slots
  obtain ⟨v,call,eq,_,_,res⟩ := Seek.runs b i (s:=RegisterMap.gather m s) work ptr
  have lifted := RegisterMap.runs _ m s.reg call
  rw [RegisterMap.store_gather] at lifted
  let v' := RegisterMap.store m s.reg v
  have keep : v'.reg (high 15) = s.reg (high 15) := by
    apply RegisterMap.outside
    intro j
    apply Fusion.slots_ne
    change j.val ≠ 15
    omega
  have res' : v'.reg (high 0) = Seek.target b rows[i.val]? :=
    (show v'.reg (m 0) = v.reg 0 from RegisterMap.inside ..).trans res
  have run := Banks.right_runs (a:=y.base.reg) lifted
  let dest := y.base.extend v'.reg
  have post : (seekOnly b i).Runs y dest selectTime y.size := by
    have same : v'.heap = y.base.heap := eq
    change (RegisterMap.program (seekAt b i) _).Runs _ (Banks.store y.base.reg v'.reg v'.heap) _ _ at run
    rw [same] at run
    exact (Routine.seq_runs _ init run).mono le_rfl (max_le le_rfl le_rfl)
  refine ⟨dest,post,by simp only [tableMem,dest,Store.base_extend],?_,(Banks.right_reg ..).trans res'⟩
  · exact (Banks.right_reg ..).trans (keep.trans (Function.update_of_ne
      (show high 15 ≠ high 0 by apply Fusion.slots_ne;decide) k (fun _ => Word.nil)))

theorem seekOnly_runs (a : Enclosed w t) (i : Fin 24)
    (before : (tableMem y).base.base.base = record t w.a.pivot) :
    ∃ v, (seekOnly b i).Runs y v selectTime t.size ∧ tableMem v = tableMem y ∧
      v.reg (regAt 15) = .nil ∧
      ((v.reg (regAt 0) = .nil ∧ ∀ z, w.sites[i.val]? = some z → z ∉ stream false w.hist) ∨
        ∃ z, w.sites[i.val]? = some z ∧ z ∈ stream false w.hist ∧ v.reg (regAt 0) = .ptr z.addr) := by
  let k := front w.addresses
  have head : y.base.reg (argReg (editArg 1)) = k := by
    change (tableMem y).base.base.base.reg (recallArg 1) = k
    rw [before]
    change ((t.extend (oldKey w.a.pivot)).extend (oldFields w.a.pivot)).reg (recallArg 1) = _
    simp only [recallArg,Store.extend,Fin.addCases_left]
    exact a.head
  have hp : y.heap = t.heap := congrArg Store.heap before
  have work : Worklist y.heap w.sites := hp.symm ▸ a.writes.queue
  obtain ⟨v,go,eq,nil,val⟩ := seekQueue_runs b i work head
  rw [show y.size = t.size from congrArg (fun g : Heap => g.keys.card) hp] at go
  refine ⟨v,go,eq,nil,?_⟩
  cases slot : w.sites[i.val]? with
  | none => rw [slot] at val;exact .inl ⟨val,by simp⟩
  | some z =>
    have ok := a.seek_matches (List.mem_of_getElem? slot)
    rw [slot,Seek.target] at val
    by_cases m : Seek.Matches b z
    · rw [ite_eq_left m] at val;exact .inr ⟨z,rfl,ok.mp m,val⟩
    rw [ite_eq_right m] at val
    exact .inl ⟨val,by simpa using mt ok.mpr m⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
