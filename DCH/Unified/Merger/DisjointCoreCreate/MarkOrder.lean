module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Mark

variable {v : Loc} {c : Cut} {vs : List Loc} {cs : List Cut} {ws : Writes} {flag : Bool}

theorem Trace.ends_sub (a : Trace flag vs cs ws) : ((pending flag cs).map Loc.point).Sublist (vs.map Loc.point) := by
  induction a with
  | done => exact List.nil_sublist _
  | skip _ _ ih | mark _ _ ih => exact .cons _ ih
  | @enter v vs c cs ws eq _ ih =>
    rw [List.map_cons,eq];exact .cons_cons _ ih
  | @leave v vs c xs _ eq _ ih =>
    rw [List.map_cons,eq]
    rw [show pending false xs = xs.flatMap ends by cases xs <;> rfl] at ih
    exact .cons_cons _ ih

theorem Trace.mem (a : Trace flag vs cs ws) (m : (v,c) ∈ ws) : v ∈ vs ∧ c ∈ cs := by
  induction a with
  | done => contradiction
  | skip _ _ ih | enter _ _ ih => exact ⟨.tail _ (ih m).1,(ih m).2⟩
  | leave _ _ ih => exact ⟨.tail _ (ih m).1,.tail _ (ih m).2⟩
  | mark _ _ ih =>
    rcases List.mem_cons.mp m with e|m
    · cases e;exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    exact ⟨.tail _ (ih m).1,(ih m).2⟩

theorem Trace.left (a : Trace false vs cs ws) (m : c ∈ cs) : c.left.point ∈ vs.map Loc.point := by
  have sub := a.ends_sub
  rw [show pending false cs = cs.flatMap ends by cases cs <;> rfl] at sub
  exact sub.subset (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,m,List.mem_cons_self⟩))

theorem Trace.later {d : Cut} (a : Trace true vs (d::cs) ws) (m : c ∈ cs) : c.left.point ∈ vs.map Loc.point :=
  a.ends_sub.subset (List.mem_map_of_mem (.tail _ (List.mem_flatMap.mpr ⟨c,m,List.mem_cons_self⟩)))

theorem Trace.right (a : Trace true vs (c::cs) ws) : c.right.point ∈ vs.map Loc.point :=
  a.ends_sub.subset List.mem_cons_self

theorem Trace.both (a : Trace false vs cs ws) (m : c ∈ cs) : Cuts.OnLane vs c := by
  have sub := a.ends_sub
  rw [show pending false cs = cs.flatMap ends by cases cs <;> rfl] at sub
  exact ⟨a.left m,sub.subset (List.mem_map_of_mem (List.mem_flatMap.mpr
    ⟨c,m,by simp [ends]⟩))⟩

def Active (key : Loc → ℝ) (flag : Bool) (vs : List Loc) (cs : List Cut) :=
  ∀ c rest, flag = true → cs = c::rest → ∀ v ∈ vs, key c.left < key v

theorem inactive (key : Loc → ℝ) (vs : List Loc) (cs : List Cut) : Active key false vs cs := by
  intro _ _ e;contradiction

theorem start {key : Loc → ℝ} (a : ∀ v ∈ vs, key c.left < key v) :
    Active key true vs (c::cs) := by
  intro _ _ _ h;cases h;exact a

theorem before {key : Loc → ℝ} (con : ∀ {x y : Loc}, x.point = y.point → key x = key y)
    (a : ∀ y ∈ vs, key v < key y) {w : Loc} (m : w.point ∈ vs.map Loc.point) :
    key v < key w := by
  obtain ⟨u,n,e⟩ := List.mem_map.mp m
  rw [← con e];exact a _ n

theorem front_free {key : Loc → ℝ} (con : ∀ {x y : Loc}, x.point = y.point → key x = key y) (a : ∀ y ∈ vs, key v < key y)
    (tr : Trace flag vs cs ws) (m : c.left.point ∈ vs.map Loc.point) :
    (v,c) ∈ ws ↔ key c.left < key v ∧ key v < key c.right := by
  constructor
  · intro e;exact (lt_irrefl _ (a _ (tr.mem e).1)).elim
  intro e;exact (e.1.asymm (before con a m)).elim

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
