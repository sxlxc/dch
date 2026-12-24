module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardTest
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Prep
import Mathlib.Tactic

/-! A physical retired slice and the live guard scan are disjoint. Thus
including the old pivot's defining cut in the retired slice removes it
from consideration before any marker comparison. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DisjointCoreBack MergerBands SymbolicCreate RenewPrep
open DCH.Unified.JoinDelete
open TieBookWrapper (Row)
variable {y : Data} {τ : Params} {c : Cut} {g : SymCutGuard}
  {j : Fin 10} {hi : Bool} {v : TieBookWrapper.Mem}
  {a : BackChain.Preparation j hi v}

theorem suspect_mem (m : c ∈ suspect w east) : c ∈ w.x.cuts b := by
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  apply linked_mem live.graph _ m
  obtain ⟨_,_,ord,_⟩ := w.post.model.span
  cases east <;> simp [ord]

def Collected (w : Work root I J K G u b flip p xs h f s out) (cs : List Cut) :=
  w.a.pivot.shortcut = none → ∀ east, ∀ c ∈ suspect w east, AtTip w east c → c.addr ∈ cs.map Cut.addr

theorem avoid_old (edit : PerturbedEdit I K b p xs J G flip) (old : Chords w.x b)
    (found : Collected w a.cs) (mc : c ∈ w.data.cuts b) (live : c.addr ∈ a.base.keys) :
    Avoids w.a.pivot.point c.symbolic := by
  obtain ⟨u,mu,addr,l,r⟩ := w.post.model.cuts _ _ mc
  have sym : c.symbolic = u.symbolic := by simp [Cut.symbolic,l,r]
  rw [sym]
  by_contra bad
  obtain ⟨clear,side,linked,tip⟩ := neighbor edit old (CutList.retained_mem.mp mu).1 bad
  have retired := found clear side _ linked tip
  apply a.input.initial.sep c.addr _ (Finmap.mem_keys.mp live)
  rw [addr,←Finmap.mem_keys,a.input.owned.keys,List.mem_toFinset]
  obtain ⟨z,mz,e⟩ := List.mem_map.mp retired
  exact List.mem_flatMap.mpr ⟨z,mz,e ▸ List.mem_cons_self⟩

private theorem guard_entry {f : Heap} {ps : List Payload} {gs : List SymCutGuard}
    (rows : Guards f ps gs) (m : g ∈ gs) :
    ∃ i, Word.ptr i ∈ ps.map (· 0) ∧ SymShortcutRow f i g.cut := by
  induction rows with
  | nil => contradiction
  | cons entry _ ih =>
    rcases List.mem_cons.mp m with rfl|later
    · obtain ⟨i,_,_,rfl,cut,_⟩ := entry
      exact ⟨i,List.mem_cons_self,cut⟩
    obtain ⟨i,mi,row⟩ := ih later
    exact ⟨i,List.mem_cons_of_mem _ mi,row⟩

private theorem untrim {f : Heap} {vs : List Loc} {i : ℕ} {r : Row}
    (lk : (trimmed f vs).lookup i = some r) (field : r 1 ≠ .nil) :
    f.lookup i = some r := by
  unfold trimmed at lk
  by_cases same : laneTail vs = some i
  · rw [same] at lk
    cases eq : f.lookup i with
    | none => simp [updField,eq] at lk
    | some row =>
      rw [updField_lookup_self _ _ eq] at lk
      obtain rfl := Option.some.inj lk
      exact (field (Function.update_self ..)).elim
  rwa [updField_lookup_ne 1 .nil same] at lk

private theorem guard_from_input (m : g ∈ a.w.guards) :
    ∃ c ∈ a.kept, c.addr ∈ a.base.keys ∧ SymShortcutRow v.heap c.addr g.cut := by
  obtain ⟨_,_,rows,ids⟩ := a.input.scratch.guards
  obtain ⟨i,mi,r,l,t,rd,left,right,west,east⟩ := guard_entry rows m
  have read := untrim rd (by rw [right];simp)
  rw [ids] at mi
  obtain ⟨c,mc,e⟩ := List.mem_map.mp mi
  obtain rfl := Word.ptr.inj e
  have point {i : ℕ} {p : TaggedPoint} (pt : TaggedPointRow (trimmed a.base a.vs) i p) :
      TaggedPointRow v.heap i p := by
    obtain ⟨_,lk,fst,snd,tag⟩ := pt
    exact ⟨_,RenewPrep.Split.baseSub a.input.initial _ _ (untrim lk (by rw [snd];simp)),
      fst,snd,tag⟩
  exact ⟨c,mc,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read),_,_,_,
    RenewPrep.Split.baseSub a.input.initial _ _ read,left,right,point west,point east⟩

theorem guard_symbol (pin : SpineFront.SurvivingCutPins w.data v.heap)
    (kept : a.kept ⊆ w.data.cuts b) (m : g ∈ a.w.guards) :
    ∃ c ∈ w.data.cuts b, c.addr ∈ a.base.keys ∧ c.symbolic = g.cut := by
  obtain ⟨c,mc,live,_,_,_,row,west,east,l,r⟩ := guard_from_input m
  obtain ⟨⟨lc,rc⟩,_,_,_,_,_,read,left,right,_⟩ := pin b c (kept mc)
  obtain rfl := Option.some.inj (read.symm.trans row)
  obtain rfl := Word.ptr.inj (left.symm.trans west)
  obtain rfl := Word.ptr.inj (right.symm.trans east)
  have lw := DisjointCoreTwoPhase.Scan.cache_eq (x:=c.left) (Cut.tagged lc) l
  have re := DisjointCoreTwoPhase.Scan.cache_eq (x:=c.right) (Cut.tagged rc) r
  exact ⟨c,kept mc,live,by simp [Cut.symbolic,lw,re]⟩

/-- No marker condition is needed when both the guard pointers and the
exterior definitions lie in the persistent part of the input heap. -/
theorem harvest (edit : PerturbedEdit I K b p xs J G flip) (old : Chords w.x b)
    (band : Band a.w y τ (painted τ J G) b)
    (found : Collected w a.cs)
    (pin : SpineFront.SurvivingCutPins w.data v.heap)
    (kept : a.kept ⊆ w.data.cuts b) (live : a.vs ⊆ w.data.lane b)
    (outside : ∀ z ∈ band.exterior, ∃ c ∈ w.data.cuts b, c.addr ∈ a.base.keys ∧ c.symbolic = z) :
    Retired w y := by
  apply retire_scan band
  · intro z mz
    obtain ⟨c,mc,addr,rfl⟩ := outside z mz
    exact avoid_old edit old found mc addr
  · intro g mg bad
    obtain ⟨c,mc,addr,eq⟩ := guard_symbol pin kept mg
    exact (bad (eq ▸ avoid_old edit old found mc addr)).elim
  rw [a.input.scratch.points]
  intro hit
  apply no_pivot w edit
  rw [←w.post.model.src]
  exact List.map_subset _ live hit

end DCH.Unified.Merger.PhysMergerFinal.Finish
