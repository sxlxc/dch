module

public import DCH.Unified.Merger.GuardWindow.Publish
public import DCH.Merger.PublishArc
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open DCH.Merger.Publish PhysMergerWindow
open DirectLinks (fieldAt at_read)
open Arena (back front)

/-- The locator's third field points at its cache. The cache has a
mixed predecessor port. Field three on the locator is the source DLL. -/
structure Routes (d : Directory) (J : Inputs) (loc : LocatorTable) (h : Rows 10) : Prop where
  valid : loc.Valid J
  rows : ∀ p ∈ J.visible, ∃ (side : Bool) (r v : CertRefine.Row) (i : ℕ) (prev bridge : Option Point),
    p ∈ J.side side ∧ h.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) ∧
    r 2 = .ptr i ∧ h.lookup i = some v ∧ r 3 = encode loc.locate prev ∧
    Previous (upperVertices (J.side side).toFinset) p prev ∧ v 5 = encode loc.locate bridge ∧
    ∀ q, bridge = some q ↔ Adjacent (upperVertices J.points) q p ∧ q ∉ J.side side

variable {d : Directory} {J : Inputs} {loc : LocatorTable} {h g : Rows 10}
    {pre post : List Point} {p : Point}

def cell (d : Directory) (loc : LocatorTable) (p : Point) : Cell := ⟨loc.locate p,d.base p,p⟩
def prior (r v : CertRefine.Row) := if v 5 = .nil then r 3 else v 5

theorem Routes.cut (a : Routes d J loc h) (eq : J.visible = pre ++ p::post) :
    ∃ i r v, h.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) ∧
      r 2 = .ptr i ∧ h.lookup i = some v ∧ prior r v = back (pre.map loc.locate) .nil := by
  obtain ⟨side,r,v,i,x,y,m,lk,base,c,rd,l,prev,b,mixed⟩ := a.rows p
    (eq ▸ List.mem_append_right _ List.mem_cons_self)
  have res := Publish.Routing.resolve m prev mixed (previous_of_cut eq)
  refine ⟨i,r,v,lk,base,c,rd,?_⟩
  rw [prior,l,b,back,List.getLast?_map,← res]
  cases y <;> simp [encode,Function.comp_def]

theorem Routes.move (a : Routes d J loc h) {is : List ℕ} (edit : Hull.Edit h g is) :
    Routes d J loc g := by
  have low (i r) (lk : h.lookup i = some r) :
      ∃ v, g.lookup i = some v ∧ ∀ f : Fin 10, f.val < 8 → v f = r f := by
    have m : i ∈ g.keys := edit.keys.symm ▸ Finmap.mem_of_lookup_eq_some lk
    obtain ⟨v,k⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact ⟨v,k,fun f lt => (at_read k f).symm.trans ((edit.low _ _ lt).trans (at_read lk f))⟩
  refine ⟨a.valid,?_⟩
  intro p m
  obtain ⟨side,r,v,i,x,y,u,lk,base,c,rd,l,prev,b,mixed⟩ := a.rows p m
  obtain ⟨r',k,eq⟩ := low _ _ lk
  obtain ⟨v',k',eq'⟩ := low _ _ rd
  exact ⟨side,r',v',i,x,y,u,k,(eq 0 (by decide)).trans base,(eq 2 (by decide)).trans c,
    k',(eq 3 (by decide)).trans l,prev,(eq' 5 (by decide)).trans b,mixed⟩

def read : Step 16 10 := .seqList [
  .read 0 2 1,.read 1 5 1,.ifEq 1 8 (.read 0 3 1) .skip]
def push : Step 16 10 := .seqList [read,.write 0 9 6,.copy 0 6,.copy 1 0]
def loop : CertRefine.Program := repeatWhileNeq 0 10 8 (push.toRoutine 8)

variable {s : Mem}

theorem read_exec {i j : ℕ} {r v : CertRefine.Row}
    (ptr : s.reg 0 = .ptr i) (nil : s.reg 8 = .nil)
    (lk : s.heap.lookup i = some r) (cache : r 2 = .ptr j) (rd : s.heap.lookup j = some v) :
    read.exec s = some (s.put 1 (prior r v)) := by
  by_cases eq : v 5 = .nil <;>
    simp +decide [read,Step.seqList,Step.exec,Store.put,ptr,lk,cache,rd,prior,eq,nil]

theorem step (a : Routes d J loc s.heap) (eq : J.visible = pre ++ p::post)
    (ptr : s.reg 0 = .ptr (loc.locate p)) (nil : s.reg 8 = .nil) :
    ∃ t, (push.toRoutine 8).Runs s t 12 s.size ∧
      t.reg 0 = back (pre.map loc.locate) .nil ∧ t.reg 6 = s.reg 0 ∧
      t.reg 8 = .nil ∧ t.reg 10 = s.reg 10 ∧ t.reg 12 = s.reg 12 ∧
      Hull.Edit s.heap t.heap [loc.locate p] ∧
      ∃ r, t.heap.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) ∧ r 9 = s.reg 6 := by
  obtain ⟨i,r,v,lk,b,c,rd,out⟩ := a.cut eq
  let u := s.put 1 (prior r v)
  let t : Mem := ⟨((u.put 6 (s.reg 0)).put 0 (prior r v)).reg,
    s.heap.insert (loc.locate p) (Function.update r 9 (s.reg 6))⟩
  have ev : push.exec s = some t := by
    change (read.seq (.seqList [.write 0 9 6,.copy 0 6,.copy 1 0])).exec s = _
    rw [Step.exec,read_exec ptr nil lk c rd]
    simp +decide [Step.seqList,Step.exec,Store.put,ptr,lk,t,u]
  have edit := (Hull.touch_spec (d:=1) (xs:=[loc.locate p]) (r:=s.reg 6)
    (h:=s.heap) (l:=.ptr (loc.locate p)) (.inr ⟨_,Finmap.mem_of_lookup_eq_some lk,rfl⟩)
    (fun _ e => by simp [Word.ptr.inj e])).1
  refine ⟨t,(Step.sound _ _ ev).1,?_,?_,?_,?_,?_,?_,_,Finmap.lookup_insert _,?_,Function.update_self ..⟩
  all_goals try solve | simp +decide [t,u,Store.put,out,nil,b]
  simpa [Hull.touch,Link.putField,lk] using edit

end Arc

end DCH.Unified.Merger.GuardWindowBridge
