module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ShortenedCuts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RaisedGeometry
import Mathlib.Tactic

/-! Track the extent of every surviving definition back to an old one.
Distinct revised cuts have distinct old witnesses, and the surviving
intervals can only shrink. -/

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

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


open CutList DisjointCoreCreate
variable {lo hi t' : Scratch} {d : Bool} {g' : Heap} {j k : Shortcut} {q : Cut}

def reviseSide (x : Data) (b : Bool) (lo hi : Scratch) (d : Bool) (c : Cut) :=
  if d = b then revise x b lo hi c else some c

theorem revised_eq :
    revised x b lo hi d = (x.cuts d).filterMap (reviseSide x b lo hi d) := by
  unfold reviseSide
  by_cases e : d = b
  · subst d; simp [revised]
  simp [revised,e]

theorem bounded (w : Work root I J K G u b flip p xs h f s out) (d : Bool) :
    (w.data.cuts d).length ≤ (w.data.lane d).length := by
  have sub : (w.data.cuts d).map Cut.addr ⊆ (w.data.lane d).filterMap Loc.shortcut := by
    intro i hit
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,_,_,br,_⟩ := w.post.pins _ _ mc
    exact List.mem_filterMap.mpr br.nonempty
  have n := ((simple_cuts w d).length_le_of_subset sub).trans (List.length_filterMap_le ..)
  rwa [List.length_map] at n

theorem unchanged_addr (w : Work root I J K G u b flip p xs h f s out)
    (current : CurrentOwners τ w.data d)
    (mc : c ∈ w.data.cuts d) (mq : q ∈ w.data.cuts d)
    (ev : c.symbolic.evalOption τ = some k) (eq : q.symbolic.evalOption τ = some k) :
    c = q := by
  obtain ⟨_,_,_,br,_⟩ := w.post.pins _ _ mc
  obtain ⟨v,mv,own⟩ := br.nonempty
  obtain ⟨a,same,above⟩ := (current _ mv _ mc).mp own
  obtain rfl := Option.some.inj (same.symm.trans ev)
  have hit := (current _ mv _ mq).mpr ⟨_,eq,above⟩
  exact List.inj_on_of_nodup_map (simple_cuts w d) mc mq (Option.some.inj (own.symm.trans hit))

def Transition (c q : Cut) (τ : Params) (J : Inputs) (d : Bool) :=
  let T := (J.side d).toFinset
  let S := (J.side (!d)).toFinset
  ∃ k j, c.symbolic.evalOption τ = some k ∧ q.symbolic.evalOption τ = some j ∧
    j.effective T ∧ j.Local (upperClosure S) (upperClosure T) ∧
    j.extent (upperClosure T) ⊆ k.extent (upperClosure T)

theorem Tried.transition (tried : Tried w east g t') (edit : PerturbedEdit I K b p xs J G flip)
    (mem : c ∈ w.data.cuts b) (hit : t'.reg 0 = .ptr c.addr) :
    ∀ᶠ τ in levels, ∀ q, action w.data b east t' c = some q →
      Transition c q τ (painted τ J G) b := by
  obtain ⟨_,_,_,_,pos,_,eq⟩ := tried.action_spec mem hit
  filter_upwards [pos.adjusted mem edit] with τ info
  obtain ⟨k,_,j,a,local_,_⟩ := info
  intro q change_
  rw [eq] at change_
  split at change_
  next more =>
    cases Option.some.inj change_
    exact ⟨k,j,a.prior,a.fresh,a.active.mpr more,local_,a.raised.smaller⟩
  contradiction

theorem transition (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi)
    (mem : c ∈ w.data.cuts d) :
    ∀ᶠ τ in levels, ∀ q, reviseSide w.data b lo hi d c = some q →
      Transition c q τ (painted τ J G) d := by
  have unchanged : ∀ᶠ τ in levels, Transition c c τ (painted τ J G) d := by
    filter_upwards [w.post.model.exact] with τ model
    obtain ⟨geo,_,current⟩ := model d
    obtain ⟨_,_,_,br,_⟩ := w.post.pins _ _ mem
    obtain ⟨_,m,owner⟩ := br.nonempty
    obtain ⟨k,ev,_⟩ := (current _ m c mem).mp owner
    obtain ⟨act,loc⟩ := geo.active k (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,ev⟩))
    exact ⟨k,k,ev,ev,act,loc,Subset.rfl⟩
  by_cases same : d = b
  · subst d
    by_cases l : lo.reg 0 = .ptr c.addr
    · simpa only [reviseSide,ite_true,revise,ite_eq_left l] using left.transition edit mem l
    by_cases r : hi.reg 0 = .ptr c.addr
    · simpa only [reviseSide,ite_true,revise,ite_eq_right l,ite_eq_left r] using
        right.transition edit mem r
    filter_upwards [unchanged] with τ keep
    simpa [reviseSide,revise,l,r] using keep
  filter_upwards [unchanged] with τ keep
  simpa [reviseSide,same] using keep

theorem all_transitions (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi) (d : Bool) :
    ∀ᶠ τ in levels, ∀ c ∈ w.data.cuts d, ∀ q, reviseSide w.data b lo hi d c = some q →
      Transition c q τ (painted τ J G) d := by
  have all : ∀ᶠ τ in levels, ∀ c ∈ (w.data.cuts d).toFinset, ∀ q,
      reviseSide w.data b lo hi d c = some q → Transition c q τ (painted τ J G) d :=
    (eventually_all_finset _).mpr fun _ mc => transition edit left right (List.mem_toFinset.mp mc)
  simpa only [List.mem_toFinset] using all

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
