module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TipFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Retirement
import Mathlib.Tactic

/-! The detector and shortening pass give a new list of definitions.
Drop a singleton, shorten a longer run, and preserve all other cuts.
The two endpoint readings of every remaining definition are live. -/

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

open Tip (Scratch)

def action (x : Data) (b east : Bool) (t : Scratch) (c : Cut) : Option Cut :=
  if t.reg 1 = t.reg 2 then none
  else ((x.lane b).find? (fun v => t.reg 1 == Word.ptr v.addr)).map (move east c)

def revise (x : Data) (b : Bool) (lo hi : Scratch) (c : Cut) : Option Cut :=
  if lo.reg 0 = Word.ptr c.addr then action x b false lo c
  else if hi.reg 0 = Word.ptr c.addr then action x b true hi c
  else some c

def revised (x : Data) (b : Bool) (lo hi : Scratch) (d : Bool) : List Cut :=
  if d = b then (x.cuts d).filterMap (revise x b lo hi) else x.cuts d

def OnSource (c : Cut) (J : Inputs) (G : Finset Point) (d : Bool) :=
  c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d

variable {lo hi t' : Scratch} {g' : Heap} {z' : Cut}

theorem Tried.action_spec (tried : Tried w east g t')
    (mem : c ∈ w.data.cuts b) (hit : t'.reg 0 = .ptr c.addr) :
    ∃ l r v, AtTip w east c ∧ Place w.data b east c l r v ∧ Result w.data b east c v g t' ∧
      action w.data b east t' c = if Place.More w.data b c v then some (move east c v) else none := by
  obtain ⟨z,l,r,v,mz,eq,tip,pos,res⟩ := tried.2.2.2 _ hit
  obtain rfl := List.inj_on_of_nodup_map (simple_cuts w b) mz mem eq
  refine ⟨l,r,v,tip,pos,res,?_⟩
  have marked := res.2.2.2.1
  unfold action
  by_cases active : Place.More w.data b z v
  · rw [ite_eq_left active,ite_eq_right (marked.mpr active)]
    have found : (w.data.lane b).find? (fun q => t'.reg 1 == Word.ptr q.addr) = some v := by
      obtain ⟨j,hit⟩ := Option.ne_none_iff_exists'.mp (show
        (w.data.lane b).find? (fun q => t'.reg 1 == Word.ptr q.addr) ≠ none from by
          intro miss
          have bad := List.find?_eq_none.mp miss _ pos.live
          simp [res.2.1] at bad)
      have eq : j.addr = v.addr := by
        have same := List.find?_some hit
        exact Word.ptr.inj ((beq_iff_eq.mp same).symm.trans res.2.1)
      rw [←List.inj_on_of_nodup_map (w.post.lanes b).unique (List.mem_of_find?_eq_some hit)
        pos.live eq]
      exact hit
    rw [found];rfl
  have same := not_ne_iff.mp (mt marked.mp active)
  rw [ite_eq_right active,ite_eq_left same]

theorem Tried.endpoints (tried : Tried w east g t')
    (mem : c ∈ w.data.cuts b) (hit : t'.reg 0 = .ptr c.addr)
    (fresh : action w.data b east t' c = some z') :
    OnSource z' J G b := by
  obtain ⟨_,_,_,_,pos,_,eq⟩ := tried.action_spec mem hit
  rw [eq] at fresh
  split at fresh
  · cases Option.some.inj fresh
    unfold OnSource
    rw [←w.post.model.src]
    exact pos.chord
  contradiction

theorem untouched_live (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi) (mem : c ∈ w.data.cuts b)
    (west : lo.reg 0 ≠ .ptr c.addr) (east : hi.reg 0 ≠ .ptr c.addr) :
    OnSource c J G b := by
  obtain ⟨k,mk,addr,l,r⟩ := w.post.model.cuts b c mem
  have original := (CutList.retained_mem.mp mk).1
  have valid : Avoids w.a.pivot.point k.symbolic := by
    by_contra bad
    obtain ⟨_,d,found,tip⟩ := neighbor edit old original bad
    cases d
    · exact west ((left.1.2 _).mpr ⟨k,found,tip,addr.symm⟩)
    exact east ((right.1.2 _).mpr ⟨k,found,tip,addr.symm⟩)
  rw [OnSource,l,r]
  exact ⟨lane_retains w (old k original).1 (fun _ => valid.1),
    lane_retains w (old k original).2 (fun _ => valid.2)⟩

theorem revised_live (old : ∀ d, Chords w.x d) (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi) (d : Bool)
    (mem : c ∈ revised w.data b lo hi d) :
    OnSource c J G d := by
  unfold revised at mem
  by_cases eq : d = b
  · subst d
    rw [ite_eq_left rfl] at mem
    obtain ⟨z,mz,e⟩ := List.mem_filterMap.mp mem
    unfold revise at e
    split at e
    next hit => exact left.endpoints mz hit e
    next west =>
      split at e
      next hit => exact right.endpoints mz hit e
      next east =>
        cases Option.some.inj e
        exact untouched_live (old b) edit left right mz west east
  rw [ite_eq_right eq] at mem
  obtain ⟨k,mk,_,l,r⟩ := w.post.model.cuts _ _ mem
  obtain ⟨west,east⟩ := old d k (CutList.retained_mem.mp mk).1
  rw [OnSource,l,r]
  exact ⟨lane_retains w west (fun e => (eq e).elim),lane_retains w east (fun e => (eq e).elim)⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
