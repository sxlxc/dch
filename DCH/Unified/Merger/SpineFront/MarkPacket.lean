module
public import DCH.Unified.Merger.SpineFront.MarkedPacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f (low s) owned ext x a lo hi rows l r)

open ArchivePath SymbolicApply
variable {v : Store R_win 10} {D : Directory}

def markFresh : Routine R_win 10 := .seq (win 8) buildPacket markLocators

structure MarkInputs (s : Machine) (v : Store R_win 10) : Prop where
  heap : v.heap = s.heap
  pivot : v.reg (win 16) = s.reg 125
  packet : v.reg (win 30) = s.reg 124
  west : v.reg (win 45) = s.reg 131
  center : v.reg (win 46) = s.reg 132
  east : v.reg (win 47) = s.reg 133

include post
theorem PostSlab.mark {pkt : Word} (cand : Candidates (bank s) x lo a.pivot hi pkt)
    (load : MarkInputs s v) (input : Supplied D f pkt false xs) :
    ∃ t, markFresh.Runs v t (82 + xs.length * (208 + 3 * predClock polyOrient))
      (s.size + 4*xs.length + 1) ∧ BuiltOwners D x a lo hi xs v t := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨pre,tail,span⟩ := post.near.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [span])
  have lt : pre.length+1 < (x.lane b).length := by simp [span]
  have atP : (x.lane b)[pre.length+1] = a.pivot := by simp [span,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ lt
  rw [atP] at lk
  have rd := hot_read live ov mp (post.decoded _ (by simp)) lk
  obtain ⟨part,dis⟩ := post.split.swap post.disjoint
  have read {i} {row : Row} (lk : ext.lookup i = some row) : v.heap.lookup i = some row := by
    rw [load.heap];exact part.read lk
  have sub : SymbolicCreate.HeapSub f v.heap := by
    intro i row eq
    rw [load.heap,show s.heap = owned ∪ (ext ∪ f) from post.split.eq]
    exact TieBookWrapper.rightRead post.split.sep (TieBookWrapper.rightRead post.disjoint eq)
  rw [← show v.reg (win 30) = pkt from load.packet.trans cand.packet] at input
  obtain ⟨y,first,idx,keep⟩ := buildPacket_runs (s:=v) (a:=a)
    (read ((post.keep _ (List.mem_append_left _ (TaggedLane.loc_key mp))).trans rd))
    rfl sub (load.pivot.trans cand.pivotPtr) input
  have ⟨_,patch,_,index⟩ := idx
  obtain ⟨base,sp,_⟩ := index.basic.frame patch
  have lift {i} {row : Row} (lk : ext.lookup i = some row) : y.heap.lookup i = some row := by
    rw [show y.heap = base ∪ v.heap from sp.eq]
    exact TieBookWrapper.rightRead sp.sep (read lk)
  have stored (z) (m : z ∈ [lo,a.pivot,hi]) (key : Word) (port : key = optPtr z.shortcut) :
      CandStored y.heap key (choiceOf x z) := by
    have mz := anchor_lane post.near m
    rw [port,← choice_word live.graph (inAll mz)]
    unfold choiceOf
    cases e : linkedCut x z with
    | none => rfl
    | some c =>
      have mem : c ∈ x.cuts b := by
        rw [← lane_side live.graph mz];exact List.mem_of_find?_eq_some e
      obtain ⟨⟨l,r⟩,_,head,west,east⟩ := post.definitions mem
      exact ⟨rfl,_,_,_,_,_,lift head,west,east,rfl,rfl,Cut.tagged (lift l),Cut.tagged (lift r)⟩
  obtain ⟨t,last,res⟩ := markBuilt_runs (s:=y) (a:=a) idx
    (stored lo (by simp) _ ((keep 45 (by decide) (by decide)).trans (load.west.trans cand.west)))
    (stored a.pivot (by simp) _ ((keep 46 (by decide) (by decide)).trans (load.center.trans cand.center)))
    (stored hi (by simp) _ ((keep 47 (by decide) (by decide)).trans (load.east.trans cand.east)))
  have sz : v.size = s.size := by rw [Store.size,load.heap];rfl
  refine ⟨t,(Routine.seq_runs (win 8) first last).mono ?_ ?_,⟨y,res⟩,?_,
    fun i a b => (res.keep i (.inr (by omega))).trans (keep i a b)⟩
  · simp only [Nat.mul_add];omega
  · rw [←sz];exact max_le le_rfl first.output_size
  obtain ⟨k,_,_,sp,len,_⟩ := res.result
  rw [Store.size,sp.size,len,Nat.add_comm];rfl

end DCH.Unified.Merger.SpineFront
