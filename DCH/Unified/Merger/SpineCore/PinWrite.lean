module
public import DCH.Unified.Merger.SpineCore.PinGuard
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

def keep : Op := .seq (.read 18 2 22) (.write 22 8 19)
def stamp : Op := .ifEq 14 20 .skip keep
def visit : Op := .seq (.read 18 1 24) (.seq stamp (.copy 24 18))

def mark (x : Data) (τ : Params) (c : Columns) (h : Heap) (v : Loc) (z : SiteData) :=
  if (Enabled x v ∧ v.side ≠ z.polarity) ∧ c.lo z ≤ (v.eval τ).1 then write h v z else h

theorem visit_runs (cur : Cursor s a b head_ (v::vs) (z::zs))
    (val : s.reg 14 = Shadow.bit (decide ((Enabled x v ∧ v.side ≠ z.polarity) ∧ c.lo z ≤ (v.eval τ).1)))
    {row : Row} (lk : s.heap.lookup v.addr = some row)
    (nxt : row 1 = Ends.first vs)
    (cache : row 2 = .ptr v.cache) {q : Row} (rd : s.heap.lookup v.cache = some q) :
    ∃ u, (visit.toRoutine 20).Runs s u 10 s.size ∧
      Cursor u a b head_ vs (z::zs) ∧ u.heap = mark x τ c s.heap v z := by
  have vp : s.reg 18 = .ptr v.addr := cur.lane
  have zp : s.reg 19 = .ptr z.addr := cur.site
  let w := s.put 24 (Ends.first vs)
  by_cases doIt : (Enabled x v ∧ v.side ≠ z.polarity) ∧ c.lo z ≤ (v.eval τ).1
  · let out := ((w.put 22 (.ptr v.cache)).put 18 (Ends.first vs))
    let u : Machine := {out with heap := write s.heap v z}
    have ev : visit.exec s = some u := by
      simp +decide [visit,stamp,keep,Step.exec,Store.put,w,out,u,vp,zp,lk,nxt,cache,
        cur.nil,val,doIt,Shadow.bit,rd,write,updField]
    exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,
      ⟨cur.tape,cur.root,rfl,cur.site,cur.nil,cur.head⟩,by rw [mark,ite_eq_left doIt]⟩
  let u := w.put 18 (Ends.first vs)
  have ev : visit.exec s = some u := by
    simp +decide [visit,stamp,Step.exec,Store.put,w,u,vp,lk,nxt,cur.nil,val,doIt,Shadow.bit]
  exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,
    ⟨cur.tape,cur.root,rfl,cur.site,cur.nil,cur.head⟩,by rw [mark,ite_eq_right doIt];rfl⟩

theorem mark_ok (live : LiveGraph x r base g tab) (st : State x g h) (sp : Split k h f)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x) (τ : Params) (c : Columns) :
    State x g (mark x τ c h v z) ∧ Split (mark x τ c k v z) (mark x τ c h v z) f ∧
    (Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 → Extract.Pin (mark x τ c h v z) v (.ptr z.addr)) ∧
    ∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i := by
  unfold mark
  split
  · obtain ⟨state,out,pin⟩ := update live st sp mv mz
    exact ⟨state,out,fun _ _ _ => pin,fun _ e => updField_lookup_ne _ _ (mt Option.some.inj e.symm)⟩
  rename_i n
  exact ⟨st,sp,fun e d p => (n ⟨⟨e,d⟩,p⟩).elim,fun _ _ => rfl⟩

end Pin

end DCH.Unified.Merger.SpineCore.Init
