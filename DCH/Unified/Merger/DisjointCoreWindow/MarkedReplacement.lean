module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerAssets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open TaggedLane SymbolicApply
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {xs : List Point} {s t : Store R_win 10} {x : Data}
  {h f : Heap} {lo hi : Loc} {a : Anchors} {u : IncidentRec} {old : InitLane.Wide}

structure MarkedReplacement (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) (f : Heap) : Prop where
  keys : t.heap.keys = s.heap.keys
  keep : ∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)
  result : ∃ k, ∃ vs : List Loc, ∃ e, let marked := vs.map (assigned x lo a.pivot hi)
    Split t.heap k f ∧ k.keys.card = 4 * xs.length ∧
    Committed s.heap t.heap (winnerWord x lo a.pivot hi) vs ∧
    marked.map Loc.point = packet false a.pivot.side xs ∧
    Tagged k marked (fun _ _ => none) ∧ Assets k marked ∧
    (∀ v ∈ marked, ∀ w ∈ marked, v.node ≠ w.addr) ∧
    Ends (mainBank t) k (marked.map Loc.addr) (marked.map Loc.node) e ∧
    (mainBank t).reg 8 = .nil ∧
    t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (payload marked) then 1 else 0)

def Indexed (D : Directory) (xs : List Point) (b : Bool) (f : Heap) (s : InitLane.Wide) :=
  ∃ v : InitLane.Wide, PatchRows D b false xs f (v.base (R:=16) (K:=19)) ∧
    PatchIndex.Result v s b false xs ∧
    IndexedPatch (v.base (R:=16) (K:=19)) (s.base (R:=16) (K:=19)) b xs f

theorem markIndexed_runs (made : Indexed D xs a.pivot.side f (mainBank s))
    (left : CandStored s.heap (s.reg (win 45)) (choiceOf x lo))
    (mid : CandStored s.heap (s.reg (win 46)) (choiceOf x a.pivot))
    (right : CandStored s.heap (s.reg (win 47)) (choiceOf x hi)) :
    ∃ t, markLocators.Runs s t (35 + xs.length * (112 + 3 * predClock polyOrient)) s.size ∧
      MarkedReplacement x a lo hi xs s t f := by
  obtain ⟨v,rows,res,idx⟩ := made
  obtain ⟨k,sp,sz,sub⟩ := idx.frame rows
  obtain ⟨vs,ads,ys,pts,acc,bk,order⟩ := idx.rows
  obtain ⟨e,ends⟩ := acc.ends (t:=mainBank s) bk order res.head sub
  obtain ⟨la,na,pa⟩ := packed_maps acc.len
  rw [← na,← la] at ends
  let us := packed vs ads
  have tag := packet_tagged acc bk order sp
  have assets := packet_assets rows acc bk order sp
  have nd := pair_unique tag.nd (by rw [la];exact acc.locators) (fun _ m _ n => packet_separate acc m n)
  have top : s.reg (win 34) = after us := by
    have eq : after us = front (us.map Loc.node) := by cases us <;> rfl
    rw [eq,show us.map Loc.node = ads from na]
    exact res.head.trans acc.start
  have path : Tagged s.heap us (fun _ _ => none) := tag.embed sp
  obtain ⟨t,run,done_,_,keep,bit⟩ := markLocators_runs path nd
    (fun _ m => Finmap.mem_of_lookup_eq_some (sp.read (Finmap.mem_iff.mp (assets.loc m)).choose_spec)) top left mid right
  have result : Committed s.heap t.heap (winnerWord x lo a.pivot hi) us := done_
  obtain ⟨w,part,keys,frame⟩ := result.frame sp (fun _ m => assets.loc m)
  have tagged := tag.move frame.nodes
  have len : us.length = xs.length := by simpa [packet] using congrArg List.length (pa.trans pts)
  rw [len] at run
  let marked := us.map (assigned x lo a.pivot hi)
  have n : marked.map Loc.node = us.map Loc.node := by unfold marked;rw [List.map_map];rfl
  have l : marked.map Loc.addr = us.map Loc.addr := by unfold marked;rw [List.map_map];rfl
  have p : marked.map Loc.point = us.map Loc.point := assigned_points
  have eq : payload marked = payload us := by simp only [payload,marked,List.map_map];rfl
  refine ⟨t,run,result.keys,keep,w,us,e,part,by rw [keys];exact sz,result,p.trans (pa.trans pts),?_,
    frame.assets assets,?_,?_,(keep 8 (by decide)).trans res.index.nil,?_⟩
  · change Tagged w marked _
    unfold Tagged;rw [l,n,p];exact tagged
  · intro y my z mz
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp my
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz
    exact packet_separate (v:=i) (w:=j) acc mi mj
  · change Ends _ w (marked.map Loc.addr) (marked.map Loc.node) e
    rw [l,n];exact result.ends ends keys keep
  change _ = Word.scalar (if flag x a lo hi (payload marked) then 1 else 0)
  rw [eq];exact bit

theorem markReplacement_runs (made : Replaced D xs a u h f old (mainBank s))
    (left : CandStored s.heap (s.reg (win 45)) (choiceOf x lo))
    (mid : CandStored s.heap (s.reg (win 46)) (choiceOf x a.pivot))
    (right : CandStored s.heap (s.reg (win 47)) (choiceOf x hi)) :
    ∃ t, markLocators.Runs s t (35 + xs.length * (112 + 3 * predClock polyOrient)) s.size ∧
      MarkedReplacement x a lo hi xs s t (stripped a u h ∪ f) :=
  markIndexed_runs (D:=D) made.built left mid right

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
