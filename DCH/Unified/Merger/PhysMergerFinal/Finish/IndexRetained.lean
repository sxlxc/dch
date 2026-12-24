module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.HitSource
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLayout
import Mathlib.Tactic

/-! Counting retained incident and shortcut destinations using their original addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

open DisjointCoreCreate InitLane
open Incident (Route start Tour walk endSplit)
variable {x : Data} {v : Loc} {l t : Segment} {P : ℕ → Prop}


open HitBalance (edge)
variable {ts : List SiteData} {a : HitBalance.Slot}

def names : Layout := ⟨Loc.addr,fun _ => false,fun _ => True⟩

theorem unique_names (ok : x.bodyIds.Nodup) : UniqueAddress names x := by
  refine ⟨ok,?_,?_⟩
  · simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at ok
    exact fun _ m _ n e => List.inj_on_of_nodup_map ok.1.1.1.1 m n e
  intro i m n
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at ok
  exact ok.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ m)) _
    ((Cut.addr_sub _).subset n) rfl

def targetAddr (u : BoundRec) : Option ℕ :=
  if u.kind = .established then
    u.line.bind fun l =>
      if l.hitB.isSome then some (l.route.getD (l.hitA.getD u.vertex).addr) else none
  else none

def SameTargets (z y : SiteData) := z.addr = y.addr ∧
  ∀ d, targetAddr (z.endAt d) = targetAddr (y.endAt d)

theorem names_write (z : SiteData) (d : Bool) (i : ℕ) :
    writes names z d i = if targetAddr (z.endAt d) = some i then [.ptr z.addr] else [] := by
  cases e : (z.endAt d).line with
  | none => simp [writes,targetAddr,e]
  | some l =>
    by_cases k : (z.endAt d).kind = .established <;>
      by_cases m : l.hitB.isSome <;> simp [writes,targetAddr,e,k,m,names]
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h

theorem retained_eq (a : List.Forall₂ SameTargets ss ts) (i) :
    requests names ss i = requests names ts i := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    simp only [requests,List.flatMap_cons] at ih ⊢
    rw [ih,names_write,names_write,names_write,names_write,h.1,h.2,h.2]

theorem targets_empty (ok : x.bodyIds.Nodup) (a : Targets x d ss)
    (off : ∀ t ∈ HitBalance.slots x d, address names t ≠ i) : requests names ss i = [] := by
  apply avoid (M:=names)
  intro z m hi est l ml w mw
  obtain ⟨src,v,mv,t,mt,hit⟩ := a z m hi est l ml w mw
  exact ⟨_,mv,fun e => off t mt (((unique_names ok).route src mv mt hit).symm.trans e),False.elim⟩

theorem retained_hits {a' : HitBalance.Slot} (ok : x.bodyIds.Nodup) (hits : Targets x d ts)
    (a : List.Forall₂ SameTargets ss ts) (m : a' ∈ HitBalance.slots x d)
    (eq : i = address names a')
    (match_ : (busy M h j).Perm (requests names ss i)) :
    (busy M h j).Perm ((hitList ts (edge x d a')).map Word.ptr) := by
  rw [←(hits.direct (unique_names ok) m).requests_eq,←eq,←retained_eq a]
  exact match_

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
