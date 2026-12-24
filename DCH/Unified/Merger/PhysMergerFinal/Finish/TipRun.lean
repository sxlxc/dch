module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TipWrite
import Mathlib.Tactic

/-! One constant-time pointer routine shortens a long cut or reports
that its singleton run must instead be retired. No allocation or raw
owner sweep occurs in the long case. -/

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

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

variable {i : ℕ}

def run (east : Bool) := (shortenStep east).toRoutine 4
def fee := (shortenStep true).cost

theorem installed_keys (pins : PinnedLane x g b) (mc : c ∈ x.cuts b) :
    (installed g east c v).keys = g.keys := by
  obtain ⟨⟨l,r⟩,_⟩ := pins.pins _ _ mc
  have old : g.lookup (tip east c).cache = some (cutPointRow (tip east c).point) := by
    cases east
    · exact r
    exact l
  rw [installed,updField_keys,updField_keys,keys_insert_eq,
    Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some old)]

theorem untouched {i : ℕ} (vaddr : i ≠ v.addr)
    (caddr : i ≠ c.addr) (cache : i ≠ (tip east c).cache) :
    (installed g east c v).lookup i = g.lookup i := by
  rw [installed,updField_lookup_ne _ _ (mt Option.some.inj vaddr.symm),
    updField_lookup_ne _ _ (mt Option.some.inj caddr.symm),Finmap.lookup_insert_of_ne _ cache]

def Result (x : Data) (b east : Bool) (c : Cut) (v : Loc) (g : Heap) (t : Tip.Scratch) :=
  t.reg 0 = .ptr c.addr ∧ t.reg 1 = .ptr v.addr ∧ t.heap.keys = g.keys ∧
    (t.reg 1 ≠ t.reg 2 ↔ Place.More x b c v) ∧
    t.heap = if Place.More x b c v then installed g east c v else g

theorem run_direct (pins : PinnedLane w.data m.heap b)
    (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : c ∈ w.data.cuts b) (tip : AtTip w east c) (ptr : m.reg 0 = .ptr c.addr) :
    ∃ t l r v, (run east).Runs m t fee m.size ∧ Place w.data b east c l r v ∧
      Result w.data b east c v m.heap t := by
  obtain ⟨l,r,v,u',row,a,lk,path,other,iff⟩ := ends w old edit pins mc tip
  let n := m.put 1 (.ptr v.addr)
  let q := n.put 2 (.ptr u'.addr)
  have first : (reach east 1).exec m = some n := reach_exec ptr lk path _
  have second : (reach (!east) 2).exec n = some q := reach_exec
    (m:=n) (by simp +decide [n,Store.put,ptr]) lk other _
  have key : inputs c v u'.addr q := by simp +decide [inputs,q,n,Store.put,ptr]
  have post {t} (go : (shortenStep east).exec m = some t) : (run east).Runs m t fee m.size := by
    have step := (Step.sound _ 4 go).1
    cases east <;> exact step
  by_cases more : Place.More w.data b c v
  · have ne : q.reg 1 ≠ q.reg 2 := by rw [key.2.1,key.2.2];exact mt Word.ptr.inj (iff.mp more)
    obtain ⟨t,upd,hp,ok⟩ := update_exec (m:=q) east pins mc a.live key
    refine ⟨t,l,r,v,post (Step.exec_seq first (Step.exec_seq second (Step.exec_ifEq_false ne upd))),
      a,ok.1,ok.2.1,?_,?_,?_⟩
    · rw [hp];exact installed_keys pins mc
    · rw [ok.2.1,ok.2.2,ne_eq,Word.ptr.injEq];exact iff.symm
    rw [ite_eq_left more];exact hp
  have same : q.reg 1 = q.reg 2 := by
    rw [key.2.1,key.2.2,Word.ptr.injEq];exact not_ne_iff.mp (mt iff.mpr more)
  refine ⟨q,l,r,v,post (Step.exec_seq first (Step.exec_seq second
    (Step.exec_ifEq_true same (Step.exec_skip _)))),a,key.1,key.2.1,rfl,?_,?_⟩
  · simp [same,more]
  rw [ite_eq_right more];rfl

theorem run_detected (w : Work root I J K G u b flip p xs h f s out)
    (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : CertRefine.Seed.Contains w.ext m.heap)
    (answer : Tip.Matches w east (.ptr i)) (ptr : m.reg 0 = .ptr i) :
    ∃ t c l r v, (run east).Runs m t fee m.size ∧ c ∈ w.data.cuts b ∧ c.addr = i ∧
      AtTip w east c ∧ Place w.data b east c l r v ∧ Result w.data b east c v m.heap t := by
  obtain ⟨c,mc,rfl,tip⟩ := current_tip w answer
  obtain ⟨t,l,r,v,go,near,post⟩ := run_direct (front_pinned w.post sub _) old edit mc tip ptr
  exact ⟨t,c,l,r,v,go,mc,rfl,tip,near,post⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
